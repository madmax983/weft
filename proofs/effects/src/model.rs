//! # Weft algebraic effects: the abstract machine
//!
//! This file defines the dynamic semantics. `checker.rs` defines the static rules.
//!
//! * A program is a map from block ids to blocks. A block has a signature and
//!   an instruction sequence. Each instruction goes on to the next one, except
//!   `Goto`, which jumps to one of its targets (a CFG).
//! * The state has a stack of frames. A frame is a code frame or a handler frame.
//! * `Handle` mints a fresh handler id `c`. The id is the capability. The body
//!   receives `c` in its capability environment `env`. A handle can move
//!   linear values into the body, as a call does (`moves`). A call passes
//!   capabilities explicitly (capability passing). A perform names a capability
//!   by index into `env`, so it reaches the handler that minted it (lexical).
//! * `Perform` captures the frames from the handler frame up to the top as a
//!   continuation. The clause runs in place of the handler frame.
//! * `Resume` puts the captured frames back. The continuation becomes used. A
//!   `multi` continuation stays usable: each resume copies its frames. A copy
//!   shares each continuation that its frames hold.
//! * `Capture` gives the continuation of a clause frame to a value (a
//!   closure that resumes it, plan stage F16). A `once` continuation cannot
//!   resume in the frame after it. The frame keeps the record: a return
//!   drops it as before, as the interpreter does at the exit of the clause
//!   frame (`exit_clause`). The model does not follow the value: a resume
//!   through it is not a step of the model.
//! * A clause that returns without resuming its continuation aborts it (a
//!   `multi` one only if it never resumed).
//!   The captured frames go to the unwinder (`pending`). The unwinder runs
//!   `on abort` for each live linear value, top frame first, highest slot first.
//!   For a value in a kept slot (`Sig::kept`) whose abort stops at the
//!   handler of a stop capability of its frame (`Sig::stops`, the handler
//!   frame is the base of the pending list), the unwinder releases the value
//!   with no `on abort` (`step_unwind_keep`): it goes back to the handle site
//!   of that handler, and the site acquires it again after the `handle`.
//! * An operation of mode `Fail` has no continuation for its clause (a
//!   `fail`-like operation, W0504). The perform captures the frames as for a
//!   `once` operation, but the clause cannot resume them: a `resume` in the
//!   clause has no step (`err_resume_fail`). The clause returns, so the
//!   captured frames always go to the unwinder.
//! * A call can move linear values into the callee (`moves`).
//! * `Cancel` models task cancellation at a suspension point: the perform
//!   aborts at once, with the same unwinding.
//! * A near perform (`near_at`, track P "near capabilities") goes to a
//!   handler whose clauses resume first, from the handled body directly
//!   above its handler frame. The runtime does not cancel there. The
//!   machine does the perform and the `resume` of the clause in one step
//!   (`step_near`), so no state has the frames in a fresh continuation.
//!
//! Every stuck state that is an error has a named error predicate. A duplicate
//! linear value (`err_dup`) is an error too. `error` is their disjunction.

use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Names
// ---------------------------------------------------------------------------

pub type EffId = nat;

pub type BlockId = nat;

/// A local variable that holds a linear value.
pub type Slot = nat;

pub type ResId = nat;

/// A continuation id.
pub type KId = nat;

/// A handler instance id. It is also the capability for that instance.
pub type HId = nat;

// ---------------------------------------------------------------------------
// Programs
// ---------------------------------------------------------------------------

/// How often a continuation of an operation can resume.
/// * `Once`: at most one time.
/// * `Multi`: any number of times.
/// * `Fail`: never. The clause has no continuation (a `fail`-like
///   operation: the code after it has no value to go on with, W0504).
pub enum Mode {
    Once,
    Multi,
    Fail,
}

/// A block signature.
/// * `caps`: the effect of each capability parameter (the effect row).
/// * `rets`: the parameters that the block returns, as closures that capture
///   them. Each entry is an index into `caps`.
/// * `kmode`: `Some(m)` for a clause block. It receives a continuation of mode `m`.
/// * `lins`: the linear parameters. A call moves parameter `j` into slot `j`
///   of the callee. Entry `j` is the `on abort` flag of its type.
/// * `rups`: what a `resume` of a clause block passes up. `None`: each
///   capability of the frame. `Some(r)`: only the capabilities `env[r[j]]`.
///   The handle site permits `Some` only if its handled body is quiet after
///   each perform (`checker.rs`, `quiet_body`): then only the handled body
///   runs above the clause frame, and it can only return.
/// * `kept`: the kept slots (track P, "kept slots"). Slot `j` is kept if
///   `j < kept.len()` and `kept[j]`. A kept slot holds a value of a handle
///   site. When a clause of a handler of a stop capability stops an abort,
///   the value goes back to the site: the unwinder releases it with no `on
///   abort` (`step_unwind_keep`), and the site acquires it again after the
///   `handle`.
/// * `stops`: the stop capabilities. Capability parameter `j` is a stop
///   capability if `j < stops.len()` and `stops[j]`. The clauses of the
///   handler of a stop capability are inert (`checker.rs`, `inert`). At a
///   suspension point that passes up only stop capabilities, a value in a
///   kept slot needs no `on abort`.
/// * `near`: the block is the handled body of a handler whose clauses
///   resume first (track P, "near capabilities"). Its last capability
///   parameter is the capability of that handler (its own capability). A
///   `handle` starts such a block directly above its handler frame, and no
///   call starts it. A perform through the own capability from this frame
///   is near (`near_at`): it does not abort.
pub struct Sig {
    pub caps: Seq<EffId>,
    pub rets: Seq<nat>,
    pub kmode: Option<Mode>,
    pub lins: Seq<bool>,
    pub rups: Option<Seq<nat>>,
    pub kept: Seq<bool>,
    pub stops: Seq<bool>,
    pub near: bool,
}

pub enum Instr {
    /// Create a linear value in `slot`. `on_abort` tells if its type declares `on abort`.
    Acquire { slot: Slot, on_abort: bool },
    /// Consume the linear value in `slot`.
    Consume { slot: Slot },
    /// Call `block`. Capability parameter `j` of the callee is `env[caps[j]]`.
    /// The call moves the linear value in slot `moves[j]` into slot `j` of the callee.
    Call { block: BlockId, caps: Seq<nat>, moves: Seq<Slot> },
    /// `handle eff { clauses } in body`. Clause `o` handles operation `o`.
    /// The handle moves the linear value in slot `moves[j]` into slot `j` of
    /// the body, as a call does. A clause that does not resume stops the
    /// abort of the body: the unwinder finalizes the frames of the body (with
    /// the moved values), and the handle site continues.
    Handle { eff: EffId, clauses: Seq<BlockId>, body: BlockId, moves: Seq<Slot> },
    /// Perform operation `op` through capability `env[cap]`.
    Perform { cap: nat, op: nat },
    /// Resume the continuation of this clause frame. The checker counts it
    /// as a suspension point that passes up the capabilities that `rups` of
    /// the block names (all of them for `None`).
    Resume,
    /// Give the continuation of this clause frame to a value (a closure that
    /// can resume it). The frame keeps the record, so a return drops it as
    /// before. A `once` continuation cannot resume in this frame after it.
    Capture,
    /// Return. A clause that returns before it resumes drops its continuation.
    Return,
    /// Jump to one of the instructions `targets` of the block. The model keeps
    /// no data, so the choice is free. This gives a block a CFG: a branch, a
    /// join and a loop (track P stage P7).
    Goto { targets: Seq<nat> },
}

pub struct Block {
    pub sig: Sig,
    pub code: Seq<Instr>,
}

pub struct Prog {
    /// Each effect is a sequence of operations, each `once` or `multi`.
    pub effs: Map<EffId, Seq<Mode>>,
    pub blocks: Map<BlockId, Block>,
    pub main: BlockId,
}

// ---------------------------------------------------------------------------
// States
// ---------------------------------------------------------------------------

/// The state of a resource. `Released`: the unwinder gave the value back
/// to a handle site (a kept slot, `step_unwind_keep`).
pub enum RState {
    Live,
    Consumed,
    Aborted,
    Released,
}

/// A linear resource.
pub struct Res {
    pub st: RState,
    pub on_abort: bool,
}

/// A code frame.
/// * `env`: the capability environment (handler ids).
/// * `slots`: the linear values that this frame owns.
/// * `k`: the continuation of a clause frame.
pub struct CFrame {
    pub block: BlockId,
    pub pc: nat,
    pub env: Seq<HId>,
    pub slots: Map<Slot, ResId>,
    pub k: Option<KId>,
}

pub enum Frame {
    Code(CFrame),
    /// A handler frame. It delimits the continuations of its handler instance.
    Handler(HId),
}

/// What a `Handle` step records for a handler instance. It never changes.
/// `env` is the capability environment at the handle site. The clauses run in it.
pub struct HInfo {
    pub eff: EffId,
    pub clauses: Seq<BlockId>,
    pub env: Seq<HId>,
}

/// A captured continuation. Frame 0 is the handler frame. The last frame performed.
pub struct Kont {
    pub frames: Seq<Frame>,
    pub multi: bool,
    pub used: bool,
}

pub struct State {
    pub stack: Seq<Frame>,
    /// Frames that the unwinder must still finalize. Top is last.
    pub pending: Seq<Frame>,
    pub res: Map<ResId, Res>,
    pub konts: Map<KId, Kont>,
    pub hinfo: Map<HId, HInfo>,
    pub next_res: nat,
    pub next_k: nat,
    pub next_h: nat,
}

/// The initial state: one frame for `main`, no capabilities.
pub open spec fn init(prog: Prog) -> State {
    State {
        stack: seq![
            Frame::Code(
                CFrame {
                    block: prog.main,
                    pc: 0,
                    env: Seq::empty(),
                    slots: Map::empty(),
                    k: None,
                },
            ),
        ],
        pending: Seq::empty(),
        res: Map::empty(),
        konts: Map::empty(),
        hinfo: Map::empty(),
        next_res: 0,
        next_k: 0,
        next_h: 0,
    }
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

/// The machine runs code: nothing waits for the unwinder.
pub open spec fn running(s: State) -> bool {
    s.pending.len() == 0 && s.stack.len() > 0
}

/// The unwinder has work.
pub open spec fn unwinding(s: State) -> bool {
    s.pending.len() > 0
}

/// The program completed (normally or after aborts).
pub open spec fn final_state(s: State) -> bool {
    s.stack.len() == 0 && s.pending.len() == 0
}

/// The machine runs and the top frame is a code frame.
pub open spec fn top_code(s: State) -> bool {
    running(s) && s.stack.last() is Code
}

/// The top code frame.
pub open spec fn tf(s: State) -> CFrame {
    s.stack.last()->Code_0
}

/// The block and pc of `f` exist.
pub open spec fn code_ok(prog: Prog, f: CFrame) -> bool {
    prog.blocks.contains_key(f.block) && f.pc < prog.blocks[f.block].code.len()
}

/// The instruction at the pc of `f`.
pub open spec fn instr_at(prog: Prog, f: CFrame) -> Instr {
    prog.blocks[f.block].code[f.pc as int]
}

/// The machine runs, and the top code frame is at a valid instruction.
pub open spec fn at_instr(prog: Prog, s: State) -> bool {
    top_code(s) && code_ok(prog, tf(s))
}

/// `f` with its pc moved to the next instruction.
pub open spec fn adv(f: CFrame) -> CFrame {
    CFrame { pc: f.pc + 1, ..f }
}

/// The stack with its top frame replaced by `f`.
pub open spec fn upd_top(s: State, f: CFrame) -> Seq<Frame> {
    s.stack.update(s.stack.len() - 1, Frame::Code(f))
}

/// The map holds at least one entry.
pub open spec fn nonempty(m: Map<Slot, ResId>) -> bool {
    exists|sl: Slot| m.contains_key(sl)
}

/// `fr` is the handler frame of instance `h`.
pub open spec fn is_handler(fr: Frame, h: HId) -> bool {
    fr is Handler && fr->Handler_0 == h
}

/// A handler frame of `h` is on `st`.
pub open spec fn on_stack(st: Seq<Frame>, h: HId) -> bool {
    exists|j: int| 0 <= j < st.len() && #[trigger] is_handler(st[j], h)
}

/// `j` is the topmost handler frame of `h` on `st`.
pub open spec fn topmost(st: Seq<Frame>, h: HId, j: int) -> bool {
    &&& 0 <= j < st.len()
    &&& is_handler(st[j], h)
    &&& forall|j2: int| j < j2 < st.len() ==> !#[trigger] is_handler(st[j2], h)
}

/// `kid` is a continuation that nobody resumed or dropped yet (`once` or
/// `multi`).
pub open spec fn fresh_k(s: State, kid: KId) -> bool {
    s.konts.contains_key(kid) && !s.konts[kid].used
}

/// `kid` is a `once` continuation that nobody resumed or dropped yet.
pub open spec fn fresh_once(s: State, kid: KId) -> bool {
    fresh_k(s, kid) && !s.konts[kid].multi
}

/// Frame `f` holds a fresh continuation (`once` or `multi`). A return or the
/// unwinder drops it: its frames go to the unwinder (abort).
pub open spec fn holds_fresh(s: State, f: CFrame) -> bool {
    f.k is Some && fresh_k(s, f.k->0)
}

/// `sl` is the highest slot of `m` that holds a value (the unwinder takes it
/// first). The order is static: the embedding of the IR numbers the slots of a
/// frame in the order of its unwind chain (`docs/ir.md` 9.5).
pub open spec fn max_slot(m: Map<Slot, ResId>, sl: Slot) -> bool {
    m.contains_key(sl) && forall|sl2: Slot| #[trigger] m.contains_key(sl2) ==> sl2 <= sl
}

/// The map with key `j` to `vals[j]` for each index `j` of `vals`.
pub open spec fn seq_map<V>(vals: Seq<V>) -> Map<Slot, V>
    decreases vals.len(),
{
    if vals.len() == 0 {
        Map::empty()
    } else {
        seq_map(vals.drop_last()).insert((vals.len() - 1) as nat, vals.last())
    }
}

/// `m` without the keys in `ks`.
pub open spec fn remove_all<V>(m: Map<Slot, V>, ks: Seq<Slot>) -> Map<Slot, V>
    decreases ks.len(),
{
    if ks.len() == 0 {
        m
    } else {
        remove_all(m, ks.drop_last()).remove(ks.last())
    }
}

/// The values in the slots `moves` of `slots`, in the order of `moves`.
pub open spec fn moved_vals(slots: Map<Slot, ResId>, moves: Seq<Slot>) -> Seq<ResId> {
    Seq::new(moves.len(), |j: int| slots[moves[j]])
}

/// Each slot in `moves` holds a value.
pub open spec fn moves_held(f: CFrame, moves: Seq<Slot>) -> bool {
    forall|j: int| 0 <= j < moves.len() ==> f.slots.contains_key(#[trigger] moves[j])
}

/// The top pending frame, when it is a code frame.
pub open spec fn pf(s: State) -> CFrame {
    s.pending.last()->Code_0
}

/// Slot `sl` is a kept slot of a block with signature `sig`.
pub open spec fn is_kept(sig: Sig, sl: Slot) -> bool {
    sl < sig.kept.len() && sig.kept[sl as int]
}

/// Capability parameter `j` of a block with signature `sig` is a stop
/// capability.
pub open spec fn is_stop(sig: Sig, j: int) -> bool {
    0 <= j < sig.stops.len() && sig.stops[j]
}

/// `h` is the handler of a stop capability of the code frame `f`.
pub open spec fn stop_h(prog: Prog, f: CFrame, h: HId) -> bool {
    exists|j: int| #[trigger] is_stop(prog.blocks[f.block].sig, j) && j < f.env.len() && f.env[j] == h
}

/// Frame `fr` is the handler frame of a stop capability of the code frame
/// `f`.
pub open spec fn stop_base(prog: Prog, f: CFrame, fr: Frame) -> bool {
    fr is Handler && stop_h(prog, f, fr->Handler_0)
}

/// The unwinder can give the value in slot `sl` of the code frame `f` back
/// to its handle site: the slot is kept, and the abort stops at the handler
/// of a stop capability of `f` (its handler frame is the base of the
/// pending list). So the site of that `handle` is not in the pending list,
/// and it acquires the value again after the `handle`.
pub open spec fn releasable(prog: Prog, s: State, f: CFrame, sl: Slot) -> bool {
    &&& is_kept(prog.blocks[f.block].sig, sl)
    &&& s.pending.len() > 0
    &&& stop_base(prog, f, s.pending[0])
}

// ---------------------------------------------------------------------------
// Steps
// ---------------------------------------------------------------------------

/// The body returned: remove its handler frame.
pub open spec fn step_pop(s: State, s2: State) -> bool {
    running(s) && s.stack.last() is Handler && s2 == State { stack: s.stack.drop_last(), ..s }
}

/// The state after `acquire`: a fresh live resource in the slot.
pub open spec fn do_acquire(s: State, slot: Slot, on_abort: bool) -> State {
    let f = tf(s);
    State {
        stack: upd_top(s, CFrame { slots: f.slots.insert(slot, s.next_res), ..adv(f) }),
        res: s.res.insert(s.next_res, Res { st: RState::Live, on_abort }),
        next_res: s.next_res + 1,
        ..s
    }
}

/// Step: `acquire` into an empty slot.
pub open spec fn step_acquire(prog: Prog, s: State, s2: State) -> bool {
    at_instr(prog, s) && match instr_at(prog, tf(s)) {
        Instr::Acquire { slot, on_abort } => !tf(s).slots.contains_key(slot) && s2 == do_acquire(
            s,
            slot,
            on_abort,
        ),
        _ => false,
    }
}

/// The state after `consume`: the resource is consumed and the slot is empty.
pub open spec fn do_consume(s: State, slot: Slot) -> State {
    let f = tf(s);
    let r = f.slots[slot];
    State {
        stack: upd_top(s, CFrame { slots: f.slots.remove(slot), ..adv(f) }),
        res: s.res.insert(r, Res { st: RState::Consumed, ..s.res[r] }),
        ..s
    }
}

/// The resource in `slot` of `f` is live.
pub open spec fn slot_live(s: State, f: CFrame, slot: Slot) -> bool {
    f.slots.contains_key(slot) && s.res.contains_key(f.slots[slot]) && s.res[f.slots[slot]].st
        == RState::Live
}

/// Step: `consume` a live resource.
pub open spec fn step_consume(prog: Prog, s: State, s2: State) -> bool {
    at_instr(prog, s) && match instr_at(prog, tf(s)) {
        Instr::Consume { slot } => slot_live(s, tf(s), slot) && s2 == do_consume(s, slot),
        _ => false,
    }
}

/// The call names an existing block and existing capabilities.
pub open spec fn call_ok_dyn(prog: Prog, f: CFrame, block: BlockId, caps: Seq<nat>) -> bool {
    &&& prog.blocks.contains_key(block)
    &&& forall|j: int| 0 <= j < caps.len() ==> #[trigger] caps[j] < f.env.len()
    &&& forall|j: int|
        0 <= j < prog.blocks[block].sig.rets.len() ==> #[trigger] prog.blocks[block].sig.rets[j]
            < caps.len()
}

/// The capabilities that a callee returns (as closures) to its caller.
pub open spec fn call_rets(prog: Prog, env: Seq<HId>, block: BlockId, caps: Seq<nat>) -> Seq<HId> {
    let rets = prog.blocks[block].sig.rets;
    Seq::new(rets.len(), |j: int| env[caps[rets[j] as int] as int])
}

/// The environment of a callee.
pub open spec fn call_env(env: Seq<HId>, caps: Seq<nat>) -> Seq<HId> {
    Seq::new(caps.len(), |j: int| env[caps[j] as int])
}

/// A call. The model adds the returned capabilities to the caller at once.
/// The caller is suspended until the callee returns, so this is the same as
/// adding them at the return. The values in the slots `moves` move into the
/// callee: slot `moves[j]` of the caller becomes slot `j` of the callee.
pub open spec fn do_call(prog: Prog, s: State, block: BlockId, caps: Seq<nat>, moves: Seq<Slot>) -> State {
    let f = tf(s);
    let callee = CFrame {
        block,
        pc: 0,
        env: call_env(f.env, caps),
        slots: seq_map(moved_vals(f.slots, moves)),
        k: None,
    };
    let f2 = CFrame {
        env: f.env + call_rets(prog, f.env, block, caps),
        slots: remove_all(f.slots, moves),
        ..adv(f)
    };
    State { stack: upd_top(s, f2).push(Frame::Code(callee)), ..s }
}

/// Step: a call with existing capabilities. Each moved slot holds a value.
pub open spec fn step_call(prog: Prog, s: State, s2: State) -> bool {
    at_instr(prog, s) && match instr_at(prog, tf(s)) {
        Instr::Call { block, caps, moves } => call_ok_dyn(prog, tf(s), block, caps) && moves_held(
            tf(s),
            moves,
        ) && s2 == do_call(prog, s, block, caps, moves),
        _ => false,
    }
}

/// The body exists and its returned capabilities exist.
pub open spec fn handle_ok_dyn(prog: Prog, f: CFrame, body: BlockId) -> bool {
    &&& prog.blocks.contains_key(body)
    &&& forall|j: int|
        0 <= j < prog.blocks[body].sig.rets.len() ==> #[trigger] prog.blocks[body].sig.rets[j]
            <= f.env.len()
}

/// The capabilities that a handle body returns (as closures) to the handle site.
pub open spec fn handle_rets(prog: Prog, benv: Seq<HId>, body: BlockId) -> Seq<HId> {
    let rets = prog.blocks[body].sig.rets;
    Seq::new(rets.len(), |j: int| benv[rets[j] as int])
}

/// `handle`: mint the fresh capability `c`, push the handler frame and the
/// body. The values in the slots `moves` move into the body: slot `moves[j]`
/// of the handle site becomes slot `j` of the body.
pub open spec fn do_handle(
    prog: Prog,
    s: State,
    eff: EffId,
    clauses: Seq<BlockId>,
    body: BlockId,
    moves: Seq<Slot>,
) -> State {
    let f = tf(s);
    let c = s.next_h;
    let benv = f.env.push(c);
    let f2 = CFrame {
        env: f.env + handle_rets(prog, benv, body),
        slots: remove_all(f.slots, moves),
        ..adv(f)
    };
    let b = CFrame { block: body, pc: 0, env: benv, slots: seq_map(moved_vals(f.slots, moves)), k: None };
    State {
        stack: upd_top(s, f2).push(Frame::Handler(c)).push(Frame::Code(b)),
        hinfo: s.hinfo.insert(c, HInfo { eff, clauses, env: f.env }),
        next_h: c + 1,
        ..s
    }
}

/// Step: `handle`. Each moved slot holds a value.
pub open spec fn step_handle(prog: Prog, s: State, s2: State) -> bool {
    at_instr(prog, s) && match instr_at(prog, tf(s)) {
        Instr::Handle { eff, clauses, body, moves } => handle_ok_dyn(prog, tf(s), body) && moves_held(
            tf(s),
            moves,
        ) && s2 == do_handle(prog, s, eff, clauses, body, moves),
        _ => false,
    }
}

/// The capability exists, its handler frame is on the stack, and the effect
/// of the handler declares the operation.
pub open spec fn handled(prog: Prog, s: State, f: CFrame, cap: nat, op: nat) -> bool {
    let c = f.env[cap as int];
    &&& cap < f.env.len()
    &&& on_stack(s.stack, c)
    &&& s.hinfo.contains_key(c)
    &&& prog.effs.contains_key(s.hinfo[c].eff)
    &&& op < prog.effs[s.hinfo[c].eff].len()
    &&& op < s.hinfo[c].clauses.len()
}

/// The perform can start: it is handled, `j` is the topmost handler frame of
/// the capability, and the clause block exists.
pub open spec fn perform_ok_dyn(prog: Prog, s: State, cap: nat, op: nat, j: int) -> bool {
    let f = tf(s);
    let c = f.env[cap as int];
    &&& handled(prog, s, f, cap, op)
    &&& topmost(s.stack, c, j)
    &&& prog.blocks.contains_key(s.hinfo[c].clauses[op as int])
}

/// The continuation that a perform captures: the frames from the handler
/// frame `j` up to the top. The top frame continues after the perform.
pub open spec fn captured(s: State, j: int) -> Seq<Frame> {
    s.stack.subrange(j, s.stack.len() - 1).push(Frame::Code(adv(tf(s))))
}

/// The clause frame for operation `op` of handler instance `c`. It runs the
/// clause that `c`'s handle site bound, in the environment of that site.
pub open spec fn clause_frame(s: State, c: HId, op: nat, kid: KId) -> CFrame {
    CFrame {
        block: s.hinfo[c].clauses[op as int],
        pc: 0,
        env: s.hinfo[c].env,
        slots: Map::empty(),
        k: Some(kid),
    }
}

/// The mode of operation `op` of handler instance `c`.
pub open spec fn op_mode(prog: Prog, s: State, c: HId, op: nat) -> Mode {
    prog.effs[s.hinfo[c].eff][op as int]
}

/// `perform`: capture the continuation and run the clause in place of the handler frame.
pub open spec fn do_perform(prog: Prog, s: State, c: HId, op: nat, j: int) -> State {
    State {
        stack: s.stack.subrange(0, j).push(Frame::Code(clause_frame(s, c, op, s.next_k))),
        konts: s.konts.insert(
            s.next_k,
            Kont { frames: captured(s, j), multi: op_mode(prog, s, c, op) == Mode::Multi, used: false },
        ),
        next_k: s.next_k + 1,
        ..s
    }
}

/// The perform of operation `op` through capability `cap` of the top frame,
/// with the handler frame `j` of the capability, is near (track P, "near
/// capabilities"): the block of the top frame is the handled body of a
/// handler whose clauses resume first (`Sig::near`), `cap` is its own
/// capability, the handler frame is directly below the top frame, the
/// operation is `once`, and its clause starts with `resume`. The runtime
/// does not cancel at such a perform, and the clause puts the frames back
/// at once. So the machine does the perform and the resume in one step
/// (`step_near`), and it has no `step_perform` and no `step_cancel` there.
pub open spec fn near_at(prog: Prog, s: State, cap: nat, op: nat, j: int) -> bool {
    let f = tf(s);
    let sig = prog.blocks[f.block].sig;
    let c = f.env[cap as int];
    let cl = s.hinfo[c].clauses[op as int];
    &&& sig.near
    &&& cap + 1 == sig.caps.len()
    &&& j + 2 == s.stack.len()
    &&& op_mode(prog, s, c, op) == Mode::Once
    &&& prog.blocks[cl].code.len() > 0
    &&& prog.blocks[cl].code[0] is Resume
}

/// Step: `perform` through a live handler, if the perform is not near.
pub open spec fn step_perform(prog: Prog, s: State, s2: State) -> bool {
    at_instr(prog, s) && match instr_at(prog, tf(s)) {
        Instr::Perform { cap, op } => exists|j: int|
            #[trigger] perform_ok_dyn(prog, s, cap, op, j) && !near_at(prog, s, cap, op, j) && s2 == do_perform(
                prog,
                s,
                tf(s).env[cap as int],
                op,
                j,
            ),
        _ => false,
    }
}

/// A near perform (`near_at`): the perform, then the `resume` at pc 0 of
/// the clause. The clause frame goes below the handler frame at pc 1, and
/// its continuation is used. The frames above the handler frame do not
/// move, and the top frame goes on after the perform.
pub open spec fn do_near(prog: Prog, s: State, c: HId, op: nat, j: int) -> State {
    do_resume(do_perform(prog, s, c, op, j))
}

/// Step: a near perform (`near_at`).
pub open spec fn step_near(prog: Prog, s: State, s2: State) -> bool {
    at_instr(prog, s) && match instr_at(prog, tf(s)) {
        Instr::Perform { cap, op } => exists|j: int|
            #[trigger] perform_ok_dyn(prog, s, cap, op, j) && near_at(prog, s, cap, op, j) && s2 == do_near(
                prog,
                s,
                tf(s).env[cap as int],
                op,
                j,
            ),
        _ => false,
    }
}

/// Cancellation at a suspension point: abort the continuation of the perform
/// at once. Its frames go to the unwinder. The handle site continues.
pub open spec fn do_cancel(s: State, j: int) -> State {
    State { stack: s.stack.subrange(0, j), pending: s.pending + captured(s, j), ..s }
}

/// Step: cancellation at a perform that is not near.
pub open spec fn step_cancel(prog: Prog, s: State, s2: State) -> bool {
    at_instr(prog, s) && match instr_at(prog, tf(s)) {
        Instr::Perform { cap, op } => exists|j: int|
            #[trigger] perform_ok_dyn(prog, s, cap, op, j) && !near_at(prog, s, cap, op, j) && s2 == do_cancel(s, j),
        _ => false,
    }
}

/// The clause frame has a continuation that it can resume.
pub open spec fn resume_ok_dyn(s: State, f: CFrame) -> bool {
    f.k is Some && s.konts.contains_key(f.k->0) && (s.konts[f.k->0].multi || !s.konts[f.k->0].used)
}

/// `resume`: push the captured frames. The continuation becomes used. A
/// `multi` continuation stays usable: each resume pushes a copy of its
/// frames. For a `multi` continuation, `used` means "resumed at least once",
/// so a later drop does not abort it (the copies own its frames).
pub open spec fn do_resume(s: State) -> State {
    let f = tf(s);
    let kid = f.k->0;
    let kt = s.konts[kid];
    State {
        stack: upd_top(s, adv(f)) + kt.frames,
        konts: s.konts.insert(kid, Kont { used: true, ..kt }),
        ..s
    }
}

/// Step: `resume` a usable continuation. A clause of a `Fail` operation has
/// no continuation to resume, so it has no such step.
pub open spec fn step_resume(prog: Prog, s: State, s2: State) -> bool {
    at_instr(prog, s) && instr_at(prog, tf(s)) is Resume && resume_ok_dyn(s, tf(s))
        && prog.blocks[tf(s).block].sig.kmode != Some(Mode::Fail) && s2 == do_resume(s)
}

/// Instruction `i` uses the continuation of the frame: `resume` or `capture`.
pub open spec fn uses_k(i: Instr) -> bool {
    i is Resume || i is Capture
}

/// Step: `capture` a usable continuation into a value. Only the pc of the
/// frame changes: the frame keeps the record of the continuation. A clause
/// of a `Fail` operation has no continuation to capture.
pub open spec fn step_capture(prog: Prog, s: State, s2: State) -> bool {
    at_instr(prog, s) && instr_at(prog, tf(s)) is Capture && resume_ok_dyn(s, tf(s))
        && prog.blocks[tf(s).block].sig.kmode != Some(Mode::Fail) && s2 == State {
        stack: upd_top(s, adv(tf(s))),
        ..s
    }
}

/// `return`. A clause frame with a fresh continuation drops it: the captured
/// frames go to the unwinder (abort). For a `multi` continuation that never
/// resumed, this is the abort of its computation, as `drop_now` of the
/// interpreter does. A continuation that is used is not dropped again.
pub open spec fn do_return(s: State) -> State {
    let f = tf(s);
    if holds_fresh(s, f) {
        let kid = f.k->0;
        State {
            stack: s.stack.drop_last(),
            pending: s.pending + s.konts[kid].frames,
            konts: s.konts.insert(kid, Kont { used: true, ..s.konts[kid] }),
            ..s
        }
    } else {
        State { stack: s.stack.drop_last(), ..s }
    }
}

/// Step: `return` with no live linear value.
pub open spec fn step_return(prog: Prog, s: State, s2: State) -> bool {
    at_instr(prog, s) && instr_at(prog, tf(s)) is Return && !nonempty(tf(s).slots) && s2
        == do_return(s)
}

/// Unwinder: remove a handler frame, or a code frame with nothing left to finalize.
pub open spec fn step_unwind_pop(s: State, s2: State) -> bool {
    &&& unwinding(s)
    &&& (s.pending.last() is Handler || (!holds_fresh(s, pf(s)) && !nonempty(pf(s).slots)))
    &&& s2 == State { pending: s.pending.drop_last(), ..s }
}

/// The state after the unwinder drops the continuation of the top pending frame.
pub open spec fn do_drop(s: State) -> State {
    let f = pf(s);
    let kid = f.k->0;
    State {
        pending: s.pending.update(s.pending.len() - 1, Frame::Code(CFrame { k: None, ..f }))
            + s.konts[kid].frames,
        konts: s.konts.insert(kid, Kont { used: true, ..s.konts[kid] }),
        ..s
    }
}

/// Unwinder: a frame holds a fresh continuation (`once` or `multi`). Drop it:
/// its frames go on top of the pending frames, so the unwinder finalizes them
/// first.
pub open spec fn step_unwind_drop(s: State, s2: State) -> bool {
    unwinding(s) && s.pending.last() is Code && holds_fresh(s, pf(s)) && s2 == do_drop(s)
}

/// The state after the unwinder runs `on abort` for the value in slot `sl`.
pub open spec fn do_abort(s: State, sl: Slot) -> State {
    let f = pf(s);
    let r = f.slots[sl];
    State {
        pending: s.pending.update(
            s.pending.len() - 1,
            Frame::Code(CFrame { slots: f.slots.remove(sl), ..f }),
        ),
        res: s.res.insert(r, Res { st: RState::Aborted, ..s.res[r] }),
        ..s
    }
}

/// Unwinder: run `on abort` for the value in the highest slot of the top pending frame.
pub open spec fn step_unwind_abort(s: State, s2: State) -> bool {
    &&& unwinding(s)
    &&& s.pending.last() is Code
    &&& !holds_fresh(s, pf(s))
    &&& exists|sl: Slot|
        #[trigger] max_slot(pf(s).slots, sl) && slot_live(s, pf(s), sl)
            && s.res[pf(s).slots[sl]].on_abort && s2 == do_abort(s, sl)
}

/// The state after the unwinder gives the value in slot `sl` back to the
/// handle site. The value leaves the model: the site acquires it again
/// after the `handle`.
pub open spec fn do_release(s: State, sl: Slot) -> State {
    let f = pf(s);
    let r = f.slots[sl];
    State {
        pending: s.pending.update(
            s.pending.len() - 1,
            Frame::Code(CFrame { slots: f.slots.remove(sl), ..f }),
        ),
        res: s.res.insert(r, Res { st: RState::Released, ..s.res[r] }),
        ..s
    }
}

/// Unwinder: give the value in the highest slot of the top pending frame
/// back to the handle site (a kept slot, `releasable`). No `on abort` runs.
pub open spec fn step_unwind_keep(prog: Prog, s: State, s2: State) -> bool {
    &&& unwinding(s)
    &&& s.pending.last() is Code
    &&& !holds_fresh(s, pf(s))
    &&& exists|sl: Slot|
        #[trigger] max_slot(pf(s).slots, sl) && slot_live(s, pf(s), sl) && releasable(prog, s, pf(s), sl)
            && s2 == do_release(s, sl)
}

/// The state after a jump of the top frame to instruction `pc`.
pub open spec fn do_goto(s: State, pc: nat) -> State {
    State { stack: upd_top(s, CFrame { pc, ..tf(s) }), ..s }
}

/// Step: `goto` one of the targets.
pub open spec fn step_goto(prog: Prog, s: State, s2: State) -> bool {
    at_instr(prog, s) && match instr_at(prog, tf(s)) {
        Instr::Goto { targets } => exists|i: int|
            0 <= i < targets.len() && s2 == do_goto(s, #[trigger] targets[i]),
        _ => false,
    }
}

/// One machine step.
pub open spec fn step(prog: Prog, s: State, s2: State) -> bool {
    ||| step_pop(s, s2)
    ||| step_acquire(prog, s, s2)
    ||| step_consume(prog, s, s2)
    ||| step_call(prog, s, s2)
    ||| step_handle(prog, s, s2)
    ||| step_perform(prog, s, s2)
    ||| step_near(prog, s, s2)
    ||| step_cancel(prog, s, s2)
    ||| step_resume(prog, s, s2)
    ||| step_capture(prog, s, s2)
    ||| step_return(prog, s, s2)
    ||| step_unwind_pop(s, s2)
    ||| step_unwind_drop(s, s2)
    ||| step_unwind_abort(s, s2)
    ||| step_unwind_keep(prog, s, s2)
    ||| step_goto(prog, s, s2)
}

/// An execution: each state steps to the next.
pub open spec fn is_trace(prog: Prog, tr: Seq<State>) -> bool {
    &&& tr.len() >= 1
    &&& forall|i: int| 0 <= i < tr.len() - 1 ==> step(prog, #[trigger] tr[i], tr[i + 1])
}

// ---------------------------------------------------------------------------
// Errors (stuck states that are bugs)
// ---------------------------------------------------------------------------

/// The code is malformed: no block, no instruction, an unknown callee, body
/// or clause, an index past the end of a capability list, or a `goto` with
/// no target.
pub open spec fn err_malformed(prog: Prog, s: State) -> bool {
    top_code(s) && (!code_ok(prog, tf(s)) || match instr_at(prog, tf(s)) {
        Instr::Call { block, caps, .. } => !call_ok_dyn(prog, tf(s), block, caps),
        Instr::Handle { body, .. } => !handle_ok_dyn(prog, tf(s), body),
        Instr::Perform { cap, op } => handled(prog, s, tf(s), cap, op) && !prog.blocks.contains_key(
            s.hinfo[tf(s).env[cap as int]].clauses[op as int],
        ),
        Instr::Goto { targets } => targets.len() == 0,
        _ => false,
    })
}

/// E1. A perform with no matching live handler: no such capability, its
/// handler frame is not on the stack, or the effect does not declare the operation.
pub open spec fn err_unhandled(prog: Prog, s: State) -> bool {
    at_instr(prog, s) && match instr_at(prog, tf(s)) {
        Instr::Perform { cap, op } => !handled(prog, s, tf(s), cap, op),
        _ => false,
    }
}

/// E4. A perform through a capability whose handler is gone.
pub open spec fn err_dead_cap(prog: Prog, s: State) -> bool {
    at_instr(prog, s) && match instr_at(prog, tf(s)) {
        Instr::Perform { cap, .. } => cap < tf(s).env.len() && !on_stack(
            s.stack,
            tf(s).env[cap as int],
        ),
        _ => false,
    }
}

/// E2. A resume (or a capture) of a `once` continuation that already resumed or was dropped.
pub open spec fn err_resume_used(prog: Prog, s: State) -> bool {
    let f = tf(s);
    at_instr(prog, s) && uses_k(instr_at(prog, f)) && f.k is Some && s.konts.contains_key(f.k->0)
        && !s.konts[f.k->0].multi && s.konts[f.k->0].used
}

/// A resume (or a capture) in a clause of a `Fail` operation (W0504). The
/// clause has no continuation to go on with.
pub open spec fn err_resume_fail(prog: Prog, s: State) -> bool {
    at_instr(prog, s) && uses_k(instr_at(prog, tf(s))) && prog.blocks[tf(s).block].sig.kmode == Some(
        Mode::Fail,
    )
}

/// A resume (or a capture) in a frame that has no continuation.
pub open spec fn err_no_k(prog: Prog, s: State) -> bool {
    let f = tf(s);
    at_instr(prog, s) && uses_k(instr_at(prog, f)) && (f.k is None || !s.konts.contains_key(
        f.k->0,
    ))
}

/// An acquire into a slot that holds a linear value (the old value leaks).
pub open spec fn err_overwrite(prog: Prog, s: State) -> bool {
    at_instr(prog, s) && match instr_at(prog, tf(s)) {
        Instr::Acquire { slot, .. } => tf(s).slots.contains_key(slot),
        _ => false,
    }
}

/// A consume, or a move into a call or a handle, of an empty slot (use after
/// move).
pub open spec fn err_use_moved(prog: Prog, s: State) -> bool {
    at_instr(prog, s) && match instr_at(prog, tf(s)) {
        Instr::Consume { slot } => !tf(s).slots.contains_key(slot),
        Instr::Call { moves, .. } => !moves_held(tf(s), moves),
        Instr::Handle { moves, .. } => !moves_held(tf(s), moves),
        _ => false,
    }
}

/// E3/E5. A consume of a resource that is not live: it was consumed or
/// aborted before (for example, through a duplicated frame).
pub open spec fn err_consumed_twice(prog: Prog, s: State) -> bool {
    at_instr(prog, s) && match instr_at(prog, tf(s)) {
        Instr::Consume { slot } => tf(s).slots.contains_key(slot) && !slot_live(s, tf(s), slot),
        _ => false,
    }
}

/// E3. A normal return with a live linear value (a leak).
pub open spec fn err_leak(prog: Prog, s: State) -> bool {
    at_instr(prog, s) && instr_at(prog, tf(s)) is Return && nonempty(tf(s).slots)
}

/// E3/E5. The unwinder finds a resource that is not live (finalized twice).
pub open spec fn err_unwind_dead(s: State) -> bool {
    &&& unwinding(s)
    &&& s.pending.last() is Code
    &&& !holds_fresh(s, pf(s))
    &&& exists|sl: Slot| #[trigger] max_slot(pf(s).slots, sl) && !slot_live(s, pf(s), sl)
}

/// E3. The unwinder must abort a live linear value whose type has no `on
/// abort`, and it cannot give the value back to a handle site
/// (`releasable`).
pub open spec fn err_no_on_abort(prog: Prog, s: State) -> bool {
    &&& unwinding(s)
    &&& s.pending.last() is Code
    &&& !holds_fresh(s, pf(s))
    &&& exists|sl: Slot|
        #[trigger] max_slot(pf(s).slots, sl) && slot_live(s, pf(s), sl)
            && !s.res[pf(s).slots[sl]].on_abort && !releasable(prog, s, pf(s), sl)
}

// ---------------------------------------------------------------------------
// Duplicates
// ---------------------------------------------------------------------------

/// A frame position: on the stack, in the pending list, or in a continuation.
pub enum Pos {
    Stk(nat),
    Pnd(nat),
    Knt(KId, nat),
}

/// The frame at position `p`.
pub open spec fn frame_at(s: State, p: Pos) -> Frame {
    match p {
        Pos::Stk(i) => s.stack[i as int],
        Pos::Pnd(i) => s.pending[i as int],
        Pos::Knt(k, i) => s.konts[k].frames[i as int],
    }
}

/// The frame at `p` can still run or be finalized: it is on the stack, in the
/// pending list, or in a continuation that can still resume (a fresh `once`
/// one, or a `multi` one).
pub open spec fn runnable(s: State, p: Pos) -> bool {
    match p {
        Pos::Stk(i) => i < s.stack.len(),
        Pos::Pnd(i) => i < s.pending.len(),
        Pos::Knt(k, i) => s.konts.contains_key(k) && (s.konts[k].multi || !s.konts[k].used) && i
            < s.konts[k].frames.len(),
    }
}

/// Slot `sl` of the runnable code frame at `p` holds resource `r`.
pub open spec fn slot_at(s: State, p: Pos, sl: Slot, r: ResId) -> bool {
    runnable(s, p) && frame_at(s, p) is Code && frame_at(s, p)->Code_0.slots.contains_key(sl)
        && frame_at(s, p)->Code_0.slots[sl] == r
}

/// The runnable code frame at `p` holds continuation `kid`.
pub open spec fn k_at(s: State, p: Pos, kid: KId) -> bool {
    runnable(s, p) && frame_at(s, p) is Code && frame_at(s, p)->Code_0.k == Some(kid)
}

/// E5. A duplicate: a live linear resource is in two slots of frames that can
/// still run. A fresh `once` continuation in two frames is not an error by
/// itself (track P stage L4): the copies share its record, so the first use
/// marks it used for all of them. A second use is an error: a resume is
/// `err_resume_used`, and a drop of a used continuation does nothing.
pub open spec fn err_dup(s: State) -> bool {
    exists|p1: Pos, sl1: Slot, p2: Pos, sl2: Slot, r: ResId|
        (p1 != p2 || sl1 != sl2) && #[trigger] slot_at(s, p1, sl1, r) && #[trigger] slot_at(s, p2, sl2, r)
            && s.res.contains_key(r) && s.res[r].st == RState::Live
}

/// The state is an error.
pub open spec fn error(prog: Prog, s: State) -> bool {
    ||| err_malformed(prog, s)
    ||| err_unhandled(prog, s)
    ||| err_dead_cap(prog, s)
    ||| err_resume_used(prog, s)
    ||| err_resume_fail(prog, s)
    ||| err_no_k(prog, s)
    ||| err_overwrite(prog, s)
    ||| err_use_moved(prog, s)
    ||| err_consumed_twice(prog, s)
    ||| err_leak(prog, s)
    ||| err_unwind_dead(s)
    ||| err_no_on_abort(prog, s)
    ||| err_dup(s)
}

} // verus!

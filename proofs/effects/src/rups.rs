//! # Vacuity guards: a `resume` that passes up only what the handled body can do
//!
//! The Weft probe (`tests/programs/270_rerun_clause_copy.wf`, `once_only`):
//! a clause holds a linear value across its `resume`, then performs the
//! `multi` operation `choose` of an outer handler. The handled body runs the
//! clause one time and then returns. So no frame above the clause frame can
//! perform `choose` while the clause waits in its `resume`.
//!
//! ```text
//! handle Choice { fn choose() { resume(true); resume(false) } } in {
//!     handle Log { fn log(m) { let t = mint(); resume(()); spend(t); choose() } } in log("x")
//! }
//! ```
//!
//! The model program:
//!
//! ```text
//!   effects: C = 0 (one multi operation), L = 1 (one once operation)
//!   main:  handle C { choose => cc } in b1 ; return
//!   b1:    handle L { log => cl } in b2 ; return
//!   b2:    perform L.log ; return                (quiet after its perform)
//!   cl:    acquire 0 ; resume ; consume 0 ; perform C.choose ; return
//!   cc:    resume ; resume ; return
//! ```
//!
//! With `rups` `Some([])` the `resume` of `cl` passes up no capability, and
//! the checker accepts the program. With `rups` `None` (all capabilities)
//! the multi rule fails at the `resume`. A body that performs `log` two
//! times is not quiet: the checker rejects `Some` there, because the second
//! run of `cl` can perform `choose` while the first run waits in its
//! `resume` (W0503 of `twice`).

#![allow(non_snake_case)]

use vstd::prelude::*;
use super::model::*;
use super::checker::*;
use super::line::*;

verus! {

/// The effect with the `multi` operation.
pub open spec fn RC() -> EffId {
    0
}

/// The effect with the `once` operation.
pub open spec fn RL() -> EffId {
    1
}

/// `main`.
pub open spec fn RM() -> BlockId {
    0
}

/// The body of the handler of `C`.
pub open spec fn RB1() -> BlockId {
    1
}

/// The body of the handler of `L`.
pub open spec fn RB2() -> BlockId {
    2
}

/// The clause of `log`.
pub open spec fn RCL() -> BlockId {
    3
}

/// The clause of `choose`.
pub open spec fn RCC() -> BlockId {
    4
}

/// The handled body of the probe: one `log`, then `return`.
pub open spec fn body_once() -> Seq<Instr> {
    seq![Instr::Perform { cap: 1, op: 0 }, Instr::Return]
}

/// A handled body that runs the clause two times (`twice`).
pub open spec fn body_twice() -> Seq<Instr> {
    seq![Instr::Perform { cap: 1, op: 0 }, Instr::Perform { cap: 1, op: 0 }, Instr::Return]
}

/// The clause of `log`: a value with no `on abort` lives across the
/// `resume`, then the clause performs `choose`.
pub open spec fn cl_code() -> Seq<Instr> {
    seq![
        Instr::Acquire { slot: 0, on_abort: false },
        Instr::Resume,
        Instr::Consume { slot: 0 },
        Instr::Perform { cap: 0, op: 0 },
        Instr::Return,
    ]
}

/// The probe, with the `rups` of the clause of `log` and the handled body.
pub open spec fn p_rups(rups: Option<Seq<nat>>, body: Seq<Instr>) -> Prog {
    Prog {
        effs: map![RC() => seq![Mode::Multi], RL() => seq![Mode::Once]],
        blocks: map![
            RM() => Block {
                sig: Sig { caps: seq![], rets: seq![], kmode: None, lins: seq![], rups: None, kept: seq![], stops: seq![], near: false },
                code: seq![Instr::Handle { eff: RC(), clauses: seq![RCC()], body: RB1(), moves: seq![] }, Instr::Return],
            },
            RB1() => Block {
                sig: Sig { caps: seq![RC()], rets: seq![], kmode: None, lins: seq![], rups: None, kept: seq![], stops: seq![], near: false },
                code: seq![Instr::Handle { eff: RL(), clauses: seq![RCL()], body: RB2(), moves: seq![] }, Instr::Return],
            },
            RB2() => Block {
                sig: Sig { caps: seq![RC(), RL()], rets: seq![], kmode: None, lins: seq![], rups: None, kept: seq![], stops: seq![], near: false },
                code: body,
            },
            RCL() => Block {
                sig: Sig { caps: seq![RC()], rets: seq![], kmode: Some(Mode::Once), lins: seq![], rups, kept: seq![], stops: seq![], near: false },
                code: cl_code(),
            },
            RCC() => Block {
                sig: Sig { caps: seq![], rets: seq![], kmode: Some(Mode::Multi), lins: seq![], rups: None, kept: seq![], stops: seq![], near: false },
                code: seq![Instr::Resume, Instr::Resume, Instr::Return],
            }
        ],
        main: RM(),
    }
}

/// The modes of the effects.
pub proof fn lemma_rups_modes(rups: Option<Seq<nat>>, body: Seq<Instr>)
    ensures
        has_mode(p_rups(rups, body), RC(), Mode::Multi),
        !has_mode(p_rups(rups, body), RC(), Mode::Once),
        !has_mode(p_rups(rups, body), RC(), Mode::Fail),
        has_mode(p_rups(rups, body), RL(), Mode::Once),
        !has_mode(p_rups(rups, body), RL(), Mode::Multi),
        !has_mode(p_rups(rups, body), RL(), Mode::Fail),
{
    let prog = p_rups(rups, body);
    assert(prog.effs[RC()][0] == Mode::Multi);
    assert(prog.effs[RL()][0] == Mode::Once);
}

/// `main`, `b1`, `b2` and `cc` keep the rules, for the probe with `rups`
/// `Some([])`.
pub proof fn lemma_rups_lines()
    ensures
        block_ok_line(p_rups(Some(seq![]), body_once()), RM()),
        block_ok_line(p_rups(Some(seq![]), body_once()), RB1()),
        block_ok_line(p_rups(Some(seq![]), body_once()), RB2()),
        block_ok_line(p_rups(Some(seq![]), body_once()), RCC()),
{
    let prog = p_rups(Some(seq![]), body_once());
    lemma_rups_modes(Some(seq![]), body_once());
    // main
    let m0 = ss_line(prog, RM(), 0);
    assert(m0 == SS { env: seq![], lin: Map::empty(), k: false });
    assert(handle_ret_effs(prog, seq![], RC(), RB1()) =~= Seq::<EffId>::empty());
    assert(seq![RC()] =~= m0.env.push(RC()));
    assert(clause_sig_ok(prog, m0.env, RC(), seq![RCC()]));
    assert(rups_quiet(prog, seq![RCC()], RB1()));
    assert forall|pc: nat| pc < prog.blocks[RM()].code.len() implies #[trigger] instr_ok_line(
        prog,
        prog.blocks[RM()].sig,
        ss_line(prog, RM(), pc),
        prog.blocks[RM()].code[pc as int],
    ) by {
        if pc == 0 {
        } else {
            assert(pc == 1);
        }
    }
    // b1: the clause of `log` has `rups`, and `b2` is quiet after its perform
    let b0 = ss_line(prog, RB1(), 0);
    assert(b0 == SS { env: seq![RC()], lin: Map::empty(), k: false });
    assert(handle_ret_effs(prog, seq![RC()], RL(), RB2()) =~= Seq::<EffId>::empty());
    let b1 = post(prog, prog.blocks[RB1()].sig, b0, prog.blocks[RB1()].code[0]);
    assert(b1.env =~= seq![RC()]);
    assert(seq![RC(), RL()] =~= b0.env.push(RL()));
    assert(clause_sig_ok(prog, b0.env, RL(), seq![RCL()]));
    let bc = prog.blocks[RB2()].code;
    assert(quiet_at(bc, 1));
    assert(quiet_body(prog, RB2())) by {
        assert forall|pc: int| 0 <= pc < bc.len() implies (#[trigger] bc[pc] is Perform && quiet_at(bc, pc + 1))
            || bc[pc] is Goto || bc[pc] is Return by {
            if pc == 0 {
            } else {
                assert(pc == 1);
            }
        }
    }
    assert(rups_quiet(prog, seq![RCL()], RB2()));
    assert forall|pc: nat| pc < prog.blocks[RB1()].code.len() implies #[trigger] instr_ok_line(
        prog,
        prog.blocks[RB1()].sig,
        ss_line(prog, RB1(), pc),
        prog.blocks[RB1()].code[pc as int],
    ) by {
        if pc == 0 {
            assert(any_mode(prog, b0.env, Mode::Multi) ==> all_many(prog.blocks[RB1()].sig, b1));
        } else {
            assert(pc == 1);
        }
    }
    // b2
    let c0 = ss_line(prog, RB2(), 0);
    assert(c0 == SS { env: seq![RC(), RL()], lin: Map::empty(), k: false });
    assert forall|pc: nat| pc < prog.blocks[RB2()].code.len() implies #[trigger] instr_ok_line(
        prog,
        prog.blocks[RB2()].sig,
        ss_line(prog, RB2(), pc),
        prog.blocks[RB2()].code[pc as int],
    ) by {
        if pc == 0 {
        } else {
            assert(pc == 1);
        }
    }
    // cc
    let d0 = ss_line(prog, RCC(), 0);
    assert(d0 == SS { env: seq![], lin: Map::empty(), k: true });
    assert(!any_mode(prog, d0.env, Mode::Once));
    assert(!any_mode(prog, d0.env, Mode::Multi));
    assert(!any_mode(prog, d0.env, Mode::Fail));
    assert(resume_ups(prog.blocks[RCC()].sig, d0.env) == d0.env);
    assert forall|pc: nat| pc < prog.blocks[RCC()].code.len() implies #[trigger] instr_ok_line(
        prog,
        prog.blocks[RCC()].sig,
        ss_line(prog, RCC(), pc),
        prog.blocks[RCC()].code[pc as int],
    ) by {
        if pc == 0 {
        } else if pc == 1 {
            assert(ss_line(prog, RCC(), 1) == d0);
        } else {
            assert(pc == 2);
            assert(ss_line(prog, RCC(), 1) == d0);
            assert(ss_line(prog, RCC(), 2) == d0);
        }
    }
}

/// The states of the clause of `log`.
pub proof fn lemma_cl_states(rups: Option<Seq<nat>>, body: Seq<Instr>)
    ensures
        ss_line(p_rups(rups, body), RCL(), 1) == (SS {
            env: seq![RC()],
            lin: Map::<Slot, bool>::empty().insert(0, false),
            k: true,
        }),
        ss_line(p_rups(rups, body), RCL(), 2) == (SS {
            env: seq![RC()],
            lin: Map::<Slot, bool>::empty().insert(0, false),
            k: false,
        }),
        ss_line(p_rups(rups, body), RCL(), 3) == (SS { env: seq![RC()], lin: Map::<Slot, bool>::empty(), k: false }),
        ss_line(p_rups(rups, body), RCL(), 4) == (SS { env: seq![RC()], lin: Map::<Slot, bool>::empty(), k: false }),
{
    let prog = p_rups(rups, body);
    let e0 = ss_line(prog, RCL(), 0);
    assert(seq_map(Seq::<bool>::empty()) =~= Map::<Slot, bool>::empty());
    assert(e0 == SS { env: seq![RC()], lin: Map::<Slot, bool>::empty(), k: true });
    let sig = prog.blocks[RCL()].sig;
    let m1 = Map::<Slot, bool>::empty().insert(0, false);
    assert(ss_line(prog, RCL(), 1) == post(prog, sig, e0, cl_code()[0]));
    assert(ss_line(prog, RCL(), 1).lin =~= m1);
    assert(ss_line(prog, RCL(), 2) == post(prog, sig, ss_line(prog, RCL(), 1), cl_code()[1]));
    assert(ss_line(prog, RCL(), 3) == post(prog, sig, ss_line(prog, RCL(), 2), cl_code()[2]));
    assert(m1.remove(0) =~= Map::<Slot, bool>::empty());
    assert(ss_line(prog, RCL(), 3).lin =~= Map::<Slot, bool>::empty());
    assert(ss_line(prog, RCL(), 4) == post(prog, sig, ss_line(prog, RCL(), 3), cl_code()[3]));
}

/// **The checker accepts the probe** with `rups` `Some([])`: the `resume`
/// of the clause passes up no capability, so `t` can live across it.
pub proof fn example_rups_checks()
    ensures
        check(p_rups(Some(seq![]), body_once())),
{
    let prog = p_rups(Some(seq![]), body_once());
    assert(prog.blocks.dom() =~= set![RM(), RB1(), RB2(), RCL(), RCC()]);
    lemma_rups_lines();
    lemma_rups_modes(Some(seq![]), body_once());
    lemma_cl_states(Some(seq![]), body_once());
    let sig = prog.blocks[RCL()].sig;
    let a1 = ss_line(prog, RCL(), 1);
    assert(resume_ups(sig, a1.env) =~= Seq::<EffId>::empty());
    assert(!any_mode(prog, Seq::<EffId>::empty(), Mode::Once));
    assert(!any_mode(prog, Seq::<EffId>::empty(), Mode::Multi));
    assert(!any_mode(prog, Seq::<EffId>::empty(), Mode::Fail));
    assert(block_ok_line(prog, RCL())) by {
        assert forall|pc: nat| pc < prog.blocks[RCL()].code.len() implies #[trigger] instr_ok_line(
            prog,
            sig,
            ss_line(prog, RCL(), pc),
            prog.blocks[RCL()].code[pc as int],
        ) by {
            if pc == 0 {
            } else if pc == 1 {
            } else if pc == 2 {
            } else if pc == 3 {
            } else {
                assert(pc == 4);
            }
        }
    }
    assert forall|b: BlockId| prog.blocks.contains_key(b) implies #[trigger] block_ok_line(prog, b) by {}
    lemma_check_line(prog);
}

/// **The checker rejects the probe with `rups` `None`**: the `resume`
/// passes up `C`, whose operation is `multi`, while `t` is live.
pub proof fn example_rups_none_rejected()
    ensures
        !check(p_rups(None, body_once())),
{
    let prog = p_rups(None, body_once());
    lemma_rups_modes(None, body_once());
    lemma_cl_states(None, body_once());
    let sig = prog.blocks[RCL()].sig;
    let a1 = ss_line(prog, RCL(), 1);
    let a2 = ss_line(prog, RCL(), 2);
    assert(resume_ups(sig, a1.env) == seq![RC()]);
    assert(any_mode(prog, seq![RC()], Mode::Multi)) by {
        assert(has_mode(prog, seq![RC()][0], Mode::Multi));
    }
    assert(a2.lin.contains_key(0));
    assert(!all_many(sig, a2));
    assert(!instr_ok_line(prog, sig, a1, prog.blocks[RCL()].code[1]));
    assert(!block_ok_line(prog, RCL()));
    lemma_reject_line(prog, RCL());
}

/// **The checker rejects `rups` when the handled body is not quiet**: the
/// body performs `log` two times, so a second run of the clause can
/// perform `choose` while the first run waits in its `resume`.
pub proof fn example_rups_twice_rejected()
    ensures
        !check(p_rups(Some(seq![]), body_twice())),
{
    let prog = p_rups(Some(seq![]), body_twice());
    let bc = prog.blocks[RB2()].code;
    assert(!quiet_at(bc, 1));
    assert(!quiet_body(prog, RB2())) by {
        assert(!((bc[0] is Perform && quiet_at(bc, 1)) || bc[0] is Goto || bc[0] is Return));
    }
    assert(prog.blocks[seq![RCL()][0]].sig.rups is Some);
    assert(!rups_quiet(prog, seq![RCL()], RB2()));
    let b0 = ss_line(prog, RB1(), 0);
    assert(!instr_ok_line(prog, prog.blocks[RB1()].sig, b0, prog.blocks[RB1()].code[0]));
    assert(!block_ok_line(prog, RB1()));
    lemma_reject_line(prog, RB1());
}

} // verus!

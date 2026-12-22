//! # Vacuity guards: a dead `once` continuation in a copy (track P stage L4)
//!
//! The Weft probe: a clause of a `once` operation that never resumes, and that
//! performs a `multi` operation of an outer handler.
//!
//! ```text
//! handle Choice { fn choose() { resume(true); resume(false) } } in {
//!     handle Ask { fn ask() { if choose() { 1 } else { 2 } } } in ask()
//! }
//! ```
//!
//! The model program:
//!
//! ```text
//!   effects: C = 0 (one multi operation), A = 1 (one once operation)
//!   main:  handle C { choose => cc } in b1 ; return
//!   b1:    handle A { ask => ca } in b2 ; return
//!   b2:    perform A.ask ; return
//!   ca:    goto 1 ; perform C.choose ; return
//!   cc:    resume ; resume ; return
//! ```
//!
//! The `goto` at the entry of `ca` drops `k`: the clause never resumes its
//! continuation. So the multi rule at `perform C.choose` holds. The resume in
//! `cc` copies the frame of `ca`, and the copy holds the fresh `once`
//! continuation of `ask` (a duplicate that was `err_dup` before L4).
//! The twin resumes after `perform C.choose`: the checker rejects it.

#![allow(non_snake_case)]

use vstd::prelude::*;
use super::model::*;
use super::checker::*;
use super::line::*;
use super::examples::{cf, no_slots};

verus! {

/// The effect with the `multi` operation.
pub open spec fn EC() -> EffId {
    0
}

/// The effect with the `once` operation.
pub open spec fn EA() -> EffId {
    1
}

/// `main`.
pub open spec fn DM() -> BlockId {
    0
}

/// The body of the outer handler.
pub open spec fn DB1() -> BlockId {
    1
}

/// The body of the inner handler.
pub open spec fn DB2() -> BlockId {
    2
}

/// The clause of `ask`.
pub open spec fn DCA() -> BlockId {
    3
}

/// The clause of `choose`.
pub open spec fn DCC() -> BlockId {
    4
}

/// The clause of `ask` of the probe: drop `k`, perform `choose`, return.
pub open spec fn ca_ok() -> Seq<Instr> {
    seq![Instr::Goto { targets: seq![1] }, Instr::Perform { cap: 0, op: 0 }, Instr::Return]
}

/// The twin: it resumes after `choose`.
pub open spec fn ca_bad() -> Seq<Instr> {
    seq![Instr::Goto { targets: seq![1] }, Instr::Perform { cap: 0, op: 0 }, Instr::Resume, Instr::Return]
}

/// The program with the clause code `ca` for `ask`.
pub open spec fn p_dead(ca: Seq<Instr>) -> Prog {
    Prog {
        effs: map![EC() => seq![Mode::Multi], EA() => seq![Mode::Once]],
        blocks: map![
            DM() => Block {
                sig: Sig { caps: seq![], rets: seq![], kmode: None, lins: seq![], rups: None, kept: seq![], stops: seq![], near: false },
                code: seq![Instr::Handle { eff: EC(), clauses: seq![DCC()], body: DB1(), moves: seq![] }, Instr::Return],
            },
            DB1() => Block {
                sig: Sig { caps: seq![EC()], rets: seq![], kmode: None, lins: seq![], rups: None, kept: seq![], stops: seq![], near: false },
                code: seq![Instr::Handle { eff: EA(), clauses: seq![DCA()], body: DB2(), moves: seq![] }, Instr::Return],
            },
            DB2() => Block {
                sig: Sig { caps: seq![EC(), EA()], rets: seq![], kmode: None, lins: seq![], rups: None, kept: seq![], stops: seq![], near: false },
                code: seq![Instr::Perform { cap: 1, op: 0 }, Instr::Return],
            },
            DCA() => Block {
                sig: Sig { caps: seq![EC()], rets: seq![], kmode: Some(Mode::Once), lins: seq![], rups: None, kept: seq![], stops: seq![], near: false },
                code: ca,
            },
            DCC() => Block {
                sig: Sig { caps: seq![], rets: seq![], kmode: Some(Mode::Multi), lins: seq![], rups: None, kept: seq![], stops: seq![], near: false },
                code: seq![Instr::Resume, Instr::Resume, Instr::Return],
            },
        ],
        main: DM(),
    }
}

/// The annotation of the clause of `ask`: `k` at the entry, dropped by the `goto`.
pub open spec fn ca_ann() -> Seq<SS> {
    let e = SS { env: seq![EC()], lin: Map::empty(), k: true };
    let d = SS { env: seq![EC()], lin: Map::empty(), k: false };
    seq![e, d, d]
}

/// The effect `C` has a `multi` operation, and no `once` one.
pub proof fn lemma_dead_modes(ca: Seq<Instr>)
    ensures
        has_mode(p_dead(ca), EC(), Mode::Multi),
        !any_mode(p_dead(ca), seq![EC()], Mode::Once),
{
    let prog = p_dead(ca);
    assert(prog.effs[EC()][0] == Mode::Multi);
    if any_mode(prog, seq![EC()], Mode::Once) {
        let j = choose|j: int| 0 <= j < 1 && #[trigger] has_mode(prog, seq![EC()][j], Mode::Once);
        assert(seq![EC()][j] == EC());
        let o = choose|o: int| 0 <= o < prog.effs[EC()].len() && #[trigger] prog.effs[EC()][o] == Mode::Once;
    }
}

/// `main`, `b1`, `b2` and `cc` keep the rules (straight-line blocks).
pub proof fn lemma_dead_lines(ca: Seq<Instr>)
    ensures
        block_ok_line(p_dead(ca), DM()),
        block_ok_line(p_dead(ca), DB1()),
        block_ok_line(p_dead(ca), DB2()),
        block_ok_line(p_dead(ca), DCC()),
{
    let prog = p_dead(ca);
    // main
    let m0 = ss_line(prog, DM(), 0);
    assert(m0 == SS { env: seq![], lin: Map::empty(), k: false });
    assert(handle_ret_effs(prog, seq![], EC(), DB1()) =~= Seq::<EffId>::empty());
    assert(seq![EC()] == m0.env.push(EC())) by {
        assert(seq![EC()] =~= m0.env.push(EC()));
    }
    assert(clause_sig_ok(prog, m0.env, EC(), seq![DCC()]));
    assert(!any_mode(prog, m0.env, Mode::Once));
    assert(!any_mode(prog, m0.env, Mode::Multi));
    assert forall|pc: nat| pc < prog.blocks[DM()].code.len() implies #[trigger] instr_ok_line(
        prog,
        prog.blocks[DM()].sig,
        ss_line(prog, DM(), pc),
        prog.blocks[DM()].code[pc as int],
    ) by {
        if pc == 0 {
        } else {
            assert(pc == 1);
        }
    }
    // b1
    let b0 = ss_line(prog, DB1(), 0);
    assert(b0 == SS { env: seq![EC()], lin: Map::empty(), k: false });
    assert(handle_ret_effs(prog, seq![EC()], EA(), DB2()) =~= Seq::<EffId>::empty());
    let b1 = post(prog, prog.blocks[DB1()].sig, b0, prog.blocks[DB1()].code[0]);
    assert(b1.env =~= seq![EC()]);
    assert(seq![EC(), EA()] =~= b0.env.push(EA()));
    assert(clause_sig_ok(prog, b0.env, EA(), seq![DCA()]));
    lemma_dead_modes(ca);
    assert(any_mode(prog, b0.env, Mode::Multi)) by {
        assert(has_mode(prog, b0.env[0], Mode::Multi));
    }
    assert forall|pc: nat| pc < prog.blocks[DB1()].code.len() implies #[trigger] instr_ok_line(
        prog,
        prog.blocks[DB1()].sig,
        ss_line(prog, DB1(), pc),
        prog.blocks[DB1()].code[pc as int],
    ) by {
        if pc == 0 {
        } else {
            assert(pc == 1);
        }
    }
    // b2
    let c0 = ss_line(prog, DB2(), 0);
    assert(c0 == SS { env: seq![EC(), EA()], lin: Map::empty(), k: false });
    assert forall|pc: nat| pc < prog.blocks[DB2()].code.len() implies #[trigger] instr_ok_line(
        prog,
        prog.blocks[DB2()].sig,
        ss_line(prog, DB2(), pc),
        prog.blocks[DB2()].code[pc as int],
    ) by {
        if pc == 0 {
        } else {
            assert(pc == 1);
        }
    }
    // cc
    let d0 = ss_line(prog, DCC(), 0);
    assert(d0 == SS { env: seq![], lin: Map::empty(), k: true });
    assert(!any_mode(prog, d0.env, Mode::Once));
    assert(!any_mode(prog, d0.env, Mode::Multi));
    assert forall|pc: nat| pc < prog.blocks[DCC()].code.len() implies #[trigger] instr_ok_line(
        prog,
        prog.blocks[DCC()].sig,
        ss_line(prog, DCC(), pc),
        prog.blocks[DCC()].code[pc as int],
    ) by {
        if pc == 0 {
        } else if pc == 1 {
            assert(ss_line(prog, DCC(), 1) == d0);
        } else {
            assert(pc == 2);
            assert(ss_line(prog, DCC(), 1) == d0);
            assert(ss_line(prog, DCC(), 2) == d0);
        }
    }
}

/// **The checker accepts the probe**: the clause of `ask` performs the
/// `multi` operation `choose` while its fresh `once` continuation is dead.
pub proof fn example_dead_copy_checks()
    ensures
        check(p_dead(ca_ok())),
{
    let prog = p_dead(ca_ok());
    assert(prog.blocks.dom() =~= set![DM(), DB1(), DB2(), DCA(), DCC()]);
    lemma_dead_lines(ca_ok());
    lemma_line_ann_ok(prog, DM());
    lemma_line_ann_ok(prog, DB1());
    lemma_line_ann_ok(prog, DB2());
    lemma_line_ann_ok(prog, DCC());
    let a = ca_ann();
    let blk = prog.blocks[DCA()];
    let sig = blk.sig;
    assert(entry(sig) == a[0]) by {
        assert(seq_map(Seq::<bool>::empty()) =~= Map::<Slot, bool>::empty());
    }
    lemma_dead_modes(ca_ok());
    assert(any_mode(prog, seq![EC()], Mode::Multi)) by {
        assert(has_mode(prog, seq![EC()][0], Mode::Multi));
    }
    assert forall|pc: int| 0 <= pc < a.len() implies #[trigger] instr_ok(prog, sig, a[pc], blk.code[pc]) by {}
    assert forall|pc: int| 0 <= pc < a.len() - 1 && !(blk.code[pc] is Goto) implies #[trigger] a[pc + 1] == post(
        prog,
        sig,
        a[pc],
        blk.code[pc],
    ) by {
        assert(pc == 1);
    }
    assert forall|pc: int, i: int|
        0 <= pc < a.len() && blk.code[pc] is Goto && 0 <= i < blk.code[pc]->Goto_targets.len() implies #[trigger] blk.code[pc]->Goto_targets[i]
        < a.len() && flows(a[pc], a[blk.code[pc]->Goto_targets[i] as int]) by {
        assert(pc == 0);
        assert(i == 0);
    }
    assert(ann_ok(prog, DCA(), a));
    let w = Map::<BlockId, Seq<SS>>::empty().insert(DM(), line_ann(prog, DM())).insert(
        DB1(),
        line_ann(prog, DB1()),
    ).insert(DB2(), line_ann(prog, DB2())).insert(DCA(), a).insert(DCC(), line_ann(prog, DCC()));
    assert(anns_ok(prog, w));
    lemma_check_anns(prog, w);
}

/// **The checker rejects the twin**, which resumes after `choose`: in each
/// annotation, either `k` holds at `choose` (the multi rule fails) or it does
/// not hold at the resume.
pub proof fn example_dead_copy_resume_rejected()
    ensures
        !check(p_dead(ca_bad())),
{
    let prog = p_dead(ca_bad());
    if check(prog) {
        let blk = prog.blocks[DCA()];
        assert(prog.blocks.contains_key(DCA()));
        assert(block_ok(prog, DCA()));
        let a = the_anns(prog)[DCA()];
        assert(ann_ok(prog, DCA(), a));
        assert(a.len() == 4);
        lemma_dead_modes(ca_bad());
        assert(a[0] == entry(blk.sig));
        assert(blk.code[0]->Goto_targets[0] == 1);
        assert(flows(a[0], a[1]));
        assert(a[1].env == seq![EC()]);
        assert(prog.effs[EC()][0] == Mode::Multi);
        assert(instr_ok(prog, blk.sig, a[1], blk.code[1]));
        assert(!a[1].k);
        let one: int = 1;
        assert(!(blk.code[one] is Goto));
        assert(a[one + 1] == post(prog, blk.sig, a[one], blk.code[one]));
        assert(instr_ok(prog, blk.sig, a[2], blk.code[2]));
    }
}

// ---------------------------------------------------------------------------
// A run of the probe up to the copy
// ---------------------------------------------------------------------------

/// The frames that `choose` captures: the outer handler frame, `b1`, and the
/// clause of `ask` after the perform, with the continuation of `ask`.
pub open spec fn kc_frames() -> Seq<Frame> {
    seq![Frame::Handler(0), cf(DB1(), 1, seq![0], no_slots(), None), cf(DCA(), 2, seq![0], no_slots(), Some(0))]
}

/// The continuation of `ask`.
pub open spec fn ka() -> Kont {
    Kont {
        frames: seq![Frame::Handler(1), cf(DB2(), 1, seq![0, 1], no_slots(), None)],
        multi: false,
        used: false,
    }
}

/// The two handler instances.
pub open spec fn dhinfo() -> Map<HId, HInfo> {
    Map::empty().insert(0, HInfo { eff: EC(), clauses: seq![DCC()], env: seq![] }).insert(
        1,
        HInfo { eff: EA(), clauses: seq![DCA()], env: seq![0] },
    )
}

/// The states of the run.
pub open spec fn dtr() -> Seq<State> {
    let s0 = init(p_dead(ca_ok()));
    let s1 = State {
        stack: seq![cf(DM(), 1, seq![], no_slots(), None), Frame::Handler(0), cf(DB1(), 0, seq![0], no_slots(), None)],
        hinfo: Map::empty().insert(0, HInfo { eff: EC(), clauses: seq![DCC()], env: seq![] }),
        next_h: 1,
        ..s0
    };
    let s2 = State {
        stack: seq![
            cf(DM(), 1, seq![], no_slots(), None),
            Frame::Handler(0),
            cf(DB1(), 1, seq![0], no_slots(), None),
            Frame::Handler(1),
            cf(DB2(), 0, seq![0, 1], no_slots(), None),
        ],
        hinfo: dhinfo(),
        next_h: 2,
        ..s1
    };
    let s3 = State {
        stack: seq![
            cf(DM(), 1, seq![], no_slots(), None),
            Frame::Handler(0),
            cf(DB1(), 1, seq![0], no_slots(), None),
            cf(DCA(), 0, seq![0], no_slots(), Some(0)),
        ],
        konts: Map::empty().insert(0, ka()),
        next_k: 1,
        ..s2
    };
    let s4 = State {
        stack: seq![
            cf(DM(), 1, seq![], no_slots(), None),
            Frame::Handler(0),
            cf(DB1(), 1, seq![0], no_slots(), None),
            cf(DCA(), 1, seq![0], no_slots(), Some(0)),
        ],
        ..s3
    };
    let s5 = State {
        stack: seq![cf(DM(), 1, seq![], no_slots(), None), cf(DCC(), 0, seq![], no_slots(), Some(1))],
        konts: Map::empty().insert(0, ka()).insert(1, Kont { frames: kc_frames(), multi: true, used: false }),
        next_k: 2,
        ..s4
    };
    let s6 = State {
        stack: seq![cf(DM(), 1, seq![], no_slots(), None), cf(DCC(), 1, seq![], no_slots(), Some(1))] + kc_frames(),
        konts: Map::empty().insert(0, ka()).insert(1, Kont { frames: kc_frames(), multi: true, used: true }),
        ..s5
    };
    seq![s0, s1, s2, s3, s4, s5, s6]
}

/// **The copy is reachable in an accepted program.** The run meets every
/// hypothesis of the theorems. At its last state the fresh `once`
/// continuation of `ask` is in two frames that can run: the copy on the stack
/// and the frame in the `multi` continuation (`err_dup` before L4). The
/// theorems give that no error follows: the copies cannot resume it.
pub proof fn example_dead_copy_trace()
    ensures
        check(p_dead(ca_ok())),
        is_trace(p_dead(ca_ok()), dtr()),
        dtr()[0] == init(p_dead(ca_ok())),
        fresh_once(dtr()[6], 0),
        k_at(dtr()[6], Pos::Stk(4), 0),
        k_at(dtr()[6], Pos::Knt(1, 2), 0),
{
    let prog = p_dead(ca_ok());
    example_dead_copy_checks();
    let tr = dtr();
    // handle C
    let s = tr[0];
    let d = do_handle(prog, s, EC(), seq![DCC()], DB1(), seq![]);
    assert(handle_rets(prog, seq![0], DB1()) =~= Seq::<HId>::empty());
    assert(d.stack =~= tr[1].stack);
    assert(d.hinfo =~= tr[1].hinfo);
    assert(d == tr[1]);
    assert(step_handle(prog, tr[0], tr[1]));
    // handle A
    let s = tr[1];
    let d = do_handle(prog, s, EA(), seq![DCA()], DB2(), seq![]);
    assert(handle_rets(prog, seq![0, 1], DB2()) =~= Seq::<HId>::empty());
    assert(tf(s).env + handle_rets(prog, tf(s).env.push(1), DB2()) =~= seq![0]);
    assert(tf(s).env.push(1) =~= seq![0, 1]);
    assert(d.stack =~= tr[2].stack);
    assert(d.hinfo =~= tr[2].hinfo);
    assert(d == tr[2]);
    assert(step_handle(prog, tr[1], tr[2]));
    // perform A.ask
    let s = tr[2];
    assert(is_handler(s.stack[3], 1));
    assert(on_stack(s.stack, 1));
    assert(topmost(s.stack, 1, 3));
    assert(perform_ok_dyn(prog, s, 1, 0, 3));
    let d = do_perform(prog, s, 1, 0, 3);
    assert(captured(s, 3) =~= ka().frames);
    assert(d.stack =~= tr[3].stack);
    assert(d.konts =~= tr[3].konts);
    assert(d == tr[3]);
    assert(running(s));
    assert(top_code(s));
    assert(code_ok(prog, tf(s)));
    assert(at_instr(prog, s));
    assert(tf(s).env[1] == 1);
    assert(instr_at(prog, tf(s)) == Instr::Perform { cap: 1, op: 0 });
    let i = instr_at(prog, tf(s));
    assert(i->Perform_cap == 1 && i->Perform_op == 0);
    assert(exists|j: int| #[trigger] perform_ok_dyn(prog, s, i->Perform_cap, i->Perform_op, j) && tr[3] == do_perform(prog, s, tf(s).env[i->Perform_cap as int], i->Perform_op, j));
    assert(step_perform(prog, tr[2], tr[3]));
    // goto
    let d = do_goto(tr[3], 1);
    assert(d.stack =~= tr[4].stack);
    assert(d == tr[4]);
    assert(at_instr(prog, tr[3]));
    assert(instr_at(prog, tf(tr[3])) == Instr::Goto { targets: seq![1] });
    let tg = instr_at(prog, tf(tr[3]))->Goto_targets;
    assert(tg[0] == 1);
    assert(tr[4] == do_goto(tr[3], tg[0]));
    assert(step_goto(prog, tr[3], tr[4]));
    // perform C.choose
    let s = tr[4];
    assert(is_handler(s.stack[1], 0));
    assert(on_stack(s.stack, 0));
    assert(topmost(s.stack, 0, 1));
    assert(perform_ok_dyn(prog, s, 0, 0, 1));
    let d = do_perform(prog, s, 0, 0, 1);
    assert(captured(s, 1) =~= kc_frames());
    assert(d.stack =~= tr[5].stack);
    assert(d.konts =~= tr[5].konts);
    assert(d == tr[5]);
    assert(tf(s).env[0] == 0);
    assert(instr_at(prog, tf(s)) == Instr::Perform { cap: 0, op: 0 });
    let i = instr_at(prog, tf(s));
    assert(i->Perform_cap == 0 && i->Perform_op == 0);
    assert(exists|j: int| #[trigger] perform_ok_dyn(prog, s, i->Perform_cap, i->Perform_op, j) && tr[5] == do_perform(prog, s, tf(s).env[i->Perform_cap as int], i->Perform_op, j));
    assert(step_perform(prog, tr[4], tr[5]));
    // resume: the copy
    let d = do_resume(tr[5]);
    assert(d.stack =~= tr[6].stack);
    assert(d.konts =~= tr[6].konts);
    assert(d == tr[6]);
    assert(step_resume(prog, tr[5], tr[6]));
    assert forall|i: int| 0 <= i < tr.len() - 1 implies step(prog, #[trigger] tr[i], tr[i + 1]) by {
        if i == 0 {
        } else if i == 1 {
        } else if i == 2 {
        } else if i == 3 {
        } else if i == 4 {
        } else {
            assert(i == 5);
        }
    }
    assert(tr[6].stack[4] == cf(DCA(), 2, seq![0], no_slots(), Some(0)));
    assert(tr[6].konts[1].frames[2] == cf(DCA(), 2, seq![0], no_slots(), Some(0)));
}

} // verus!

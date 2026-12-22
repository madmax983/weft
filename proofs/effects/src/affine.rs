//! # Affine values and `once` values
//!
//! Track P, "W0302, W0502 and W0503 on the effects model as built"
//! (`docs/plan/core-ir.md` 6). The model has linear values only. An affine
//! value (a value that a move ends, W0302) and a `once` value (a `once`
//! closure or a `uniq` value that a run or a move ends, W0502) are linear
//! values of the model with this encoding (a "token"):
//!
//! * the value has `on abort`: the unwinder drops it, as the run time does;
//! * a move or a run of the value is a `Consume`;
//! * a use that keeps the value is a `Consume` and a new `Acquire`
//!   ([`use_kept`]);
//! * a drop (the value is dead, or its scope ends) is a `Consume`;
//! * a `many` value is consumed before a suspension point that can copy the
//!   frame and acquired again after it: each copy has a value of its own. A
//!   `once` value is not: a copy shares it (W0503).
//!
//! With this encoding, the theorems of the model apply without change:
//!
//! * `affine_safety`: no run of an accepted program uses a value that is
//!   moved. At each `Consume` (a use, a move or a run), the slot holds a
//!   live value. This is `err_use_moved` (W0302, W0502: the value is not in
//!   the slot) and `err_consumed_twice` (W0503: a copy moved it) of
//!   `soundness`. No live value is in two frames that can run (`err_dup`).
//! * The vacuity guards: a use after a move is rejected, and a run reaches
//!   `err_use_moved` without the rule; a use that keeps the value is
//!   accepted; a `once` value live across a `multi` perform is rejected,
//!   and a run reaches `err_consumed_twice` without the rule
//!   (`examples::example_multi_is_error`); a `many` value that the encoding
//!   drops before the copy is accepted.
//!
//! A linear value needs no encoding: a use that keeps it is a `Consume`
//! and an `Acquire` with the `on abort` flag of its type ([`lin_use_kept`]).
//! The guards: a use that keeps a linear value, then its move, is
//! accepted; the same use after the move is rejected. A value that a call
//! holds across a `multi` operation of the callee (a reference argument
//! into a `!Move` value, the third rule of W0503) stays in the frame of
//! the caller across the call, and the multi rule at the call rejects it
//! ([`example_borrow_call_rejected`]).

#![allow(non_snake_case)]

use vstd::prelude::*;
use super::model::*;
use super::checker::*;
use super::line::*;
use super::safety::*;
use super::examples::*;

verus! {

/// A use of the value in `slot` that keeps it: the token is consumed and
/// acquired again.
pub open spec fn use_kept(slot: Slot) -> Seq<Instr> {
    seq![Instr::Consume { slot }, Instr::Acquire { slot, on_abort: true }]
}

/// The top frame uses (consumes) a value that is moved: the slot is empty,
/// or its value is not live (a copy of the frame consumed it).
pub open spec fn uses_moved(prog: Prog, s: State) -> bool {
    at_instr(prog, s) && match instr_at(prog, tf(s)) {
        Instr::Consume { slot } => !slot_live(s, tf(s), slot),
        _ => false,
    }
}

/// **Affine safety.** No run of an accepted program uses an affine value or
/// a `once` value after a move or a run (W0302, W0502), also through a copy
/// of a frame (W0503), and no live value is in two frames that can run.
pub proof fn affine_safety(prog: Prog, tr: Seq<State>)
    requires
        check(prog),
        is_trace(prog, tr),
        tr[0] == init(prog),
    ensures
        forall|i: int| 0 <= i < tr.len() ==> !#[trigger] uses_moved(prog, tr[i]),
        forall|i: int| 0 <= i < tr.len() ==> !err_dup(#[trigger] tr[i]),
{
    soundness(prog, tr);
    assert forall|i: int| 0 <= i < tr.len() implies !#[trigger] uses_moved(prog, tr[i]) by {
        assert(!error(prog, tr[i]));
        assert(!err_use_moved(prog, tr[i]));
        assert(!err_consumed_twice(prog, tr[i]));
    }
    assert forall|i: int| 0 <= i < tr.len() implies !err_dup(#[trigger] tr[i]) by {
        assert(!error(prog, tr[i]));
    }
}

// ---------------------------------------------------------------------------
// Vacuity guards
// ---------------------------------------------------------------------------

/// A program of one block `main` with the code `code`.
pub open spec fn p_main(code: Seq<Instr>) -> Prog {
    Prog {
        effs: Map::empty(),
        blocks: map![0nat => Block { sig: Sig { caps: seq![], rets: seq![], kmode: None, lins: seq![], rups: None, kept: seq![], stops: seq![], near: false }, code }],
        main: 0,
    }
}

/// `let x = make(); move x; move x` (W0302): `acquire x ; consume x ;
/// consume x ; return`.
pub open spec fn p_moved_twice() -> Prog {
    p_main(seq![
        Instr::Acquire { slot: 0, on_abort: true },
        Instr::Consume { slot: 0 },
        Instr::Consume { slot: 0 },
        Instr::Return,
    ])
}

/// The checker rejects a use after a move.
pub proof fn example_use_after_move_rejected()
    ensures
        !check(p_moved_twice()),
{
    let prog = p_moved_twice();
    let s2 = ss_line(prog, 0, 2);
    assert(ss_line(prog, 0, 0) == SS { env: seq![], lin: Map::empty(), k: false });
    assert(ss_line(prog, 0, 1).lin =~= Map::<Slot, bool>::empty().insert(0, true));
    assert(s2.lin =~= Map::<Slot, bool>::empty());
    assert(!instr_ok_line(prog, prog.blocks[0].sig, s2, prog.blocks[0].code[2]));
    assert(!block_ok_line(prog, 0));
    lemma_reject_line(prog, 0);
}

/// The state after `acquire x`.
pub open spec fn a1(prog: Prog) -> State {
    do_acquire(init(prog), 0, true)
}

/// The state after the move of `x`.
pub open spec fn a2(prog: Prog) -> State {
    do_consume(a1(prog), 0)
}

/// Without the rule, the run reaches a use of the moved value.
pub proof fn example_use_after_move_is_error()
    ensures
        is_trace(p_moved_twice(), seq![init(p_moved_twice()), a1(p_moved_twice()), a2(p_moved_twice())]),
        err_use_moved(p_moved_twice(), a2(p_moved_twice())),
        uses_moved(p_moved_twice(), a2(p_moved_twice())),
{
    let prog = p_moved_twice();
    let tr = seq![init(prog), a1(prog), a2(prog)];
    assert(step_acquire(prog, init(prog), a1(prog)));
    assert(tf(a1(prog)).slots.contains_key(0));
    assert(slot_live(a1(prog), tf(a1(prog)), 0));
    assert(step_consume(prog, a1(prog), a2(prog)));
    assert forall|i: int| 0 <= i < tr.len() - 1 implies step(prog, #[trigger] tr[i], tr[i + 1]) by {
        if i == 0 {
        } else {
        }
    }
    assert(!tf(a2(prog)).slots.contains_key(0));
}

/// `let x = make(); read x; move x`: `acquire x ; consume x ; acquire x ;
/// consume x ; return`. The read keeps the value ([`use_kept`]).
pub open spec fn p_kept() -> Prog {
    p_main(seq![Instr::Acquire { slot: 0, on_abort: true }] + use_kept(0) + seq![
        Instr::Consume { slot: 0 },
        Instr::Return,
    ])
}

/// The checker accepts a use that keeps the value, then a move.
pub proof fn example_kept_accepted()
    ensures
        check(p_kept()),
{
    let prog = p_kept();
    let code = prog.blocks[0].code;
    assert(code =~= seq![
        Instr::Acquire { slot: 0, on_abort: true },
        Instr::Consume { slot: 0 },
        Instr::Acquire { slot: 0, on_abort: true },
        Instr::Consume { slot: 0 },
        Instr::Return,
    ]);
    let one = Map::<Slot, bool>::empty().insert(0, true);
    assert(ss_line(prog, 0, 0) == SS { env: seq![], lin: Map::empty(), k: false });
    assert(ss_line(prog, 0, 1).lin =~= one);
    assert(ss_line(prog, 0, 2).lin =~= Map::<Slot, bool>::empty());
    assert(ss_line(prog, 0, 3).lin =~= one);
    assert(ss_line(prog, 0, 4).lin =~= Map::<Slot, bool>::empty());
    assert forall|pc: nat| pc < code.len() implies #[trigger] instr_ok_line(
        prog,
        prog.blocks[0].sig,
        ss_line(prog, 0, pc),
        code[pc as int],
    ) by {
        if pc == 0 {
        } else if pc == 1 {
        } else if pc == 2 {
        } else if pc == 3 {
        } else {
            assert(pc == 4);
        }
    }
    assert(block_ok_line(prog, 0));
    assert(prog.blocks.dom() =~= set![0nat]);
    lemma_check_line(prog);
}

/// A `once` value live across a `multi` perform (W0503) is the program
/// `p_multi_bad` of `examples.rs`: its body holds `x` (with `on abort`)
/// across the perform. The checker rejects it, and without the rule the
/// second copy of the body uses the value that the first copy moved.
pub proof fn example_once_across_multi()
    ensures
        !check(p_multi_bad()),
        uses_moved(p_multi_bad(), u8()),
{
    example_multi_rejected();
    example_multi_is_error();
}

/// A `many` value across a `multi` perform: the encoding consumes it before
/// the perform and acquires it again after it.
///
/// `body: acquire x ; consume x ; perform E.op ; acquire x ; consume x ; return`
pub open spec fn body_many() -> Seq<Instr> {
    seq![
        Instr::Acquire { slot: 0, on_abort: true },
        Instr::Consume { slot: 0 },
        Instr::Perform { cap: 0, op: 0 },
        Instr::Acquire { slot: 0, on_abort: true },
        Instr::Consume { slot: 0 },
        Instr::Return,
    ]
}

/// The program with a `many` value and a `multi` clause that resumes two
/// times.
pub open spec fn p_many() -> Prog {
    prog_of(Mode::Multi, main_ok(), seq![], body_many(), clause_twice())
}

/// The checker accepts the encoding of a `many` value across a `multi`
/// perform.
pub proof fn example_many_accepted()
    ensures
        check(p_many()),
{
    let prog = p_many();
    assert(prog.blocks.dom() =~= set![MAIN(), BODY(), CLAUSE()]);
    // main
    let m0 = ss_line(prog, MAIN(), 0);
    assert(m0 == SS { env: seq![], lin: Map::empty(), k: false });
    assert(handle_ret_effs(prog, seq![], E(), BODY()) =~= Seq::<EffId>::empty());
    assert(ss_line(prog, MAIN(), 1).env =~= Seq::<EffId>::empty());
    assert(clause_sig_ok(prog, m0.env, E(), seq![CLAUSE()]));
    assert(!any_mode(prog, m0.env, Mode::Once));
    assert(!any_mode(prog, m0.env, Mode::Fail));
    assert(!any_mode(prog, m0.env, Mode::Multi));
    assert(instr_ok_line(prog, prog.blocks[MAIN()].sig, m0, handle_E()));
    assert forall|pc: nat| pc < prog.blocks[MAIN()].code.len() implies #[trigger] instr_ok_line(
        prog,
        prog.blocks[MAIN()].sig,
        ss_line(prog, MAIN(), pc),
        prog.blocks[MAIN()].code[pc as int],
    ) by {
        if pc == 0 {
        } else {
            assert(pc == 1);
        }
    }
    assert(block_ok_line(prog, MAIN()));
    // body
    let bsig = prog.blocks[BODY()].sig;
    let one = Map::<Slot, bool>::empty().insert(0, true);
    let none = Map::<Slot, bool>::empty();
    assert(ss_line(prog, BODY(), 0) == SS { env: seq![E()], lin: Map::empty(), k: false });
    assert(ss_line(prog, BODY(), 1).lin =~= one);
    assert(ss_line(prog, BODY(), 2).lin =~= none);
    assert(ss_line(prog, BODY(), 3).lin =~= none);
    assert(ss_line(prog, BODY(), 4).lin =~= one);
    assert(ss_line(prog, BODY(), 5).lin =~= none);
    assert(ss_line(prog, BODY(), 2).env == seq![E()]);
    assert(!ss_line(prog, BODY(), 2).k);
    assert(instr_ok_line(prog, bsig, ss_line(prog, BODY(), 2), Instr::Perform { cap: 0, op: 0 }));
    assert forall|pc: nat| pc < prog.blocks[BODY()].code.len() implies #[trigger] instr_ok_line(
        prog,
        bsig,
        ss_line(prog, BODY(), pc),
        prog.blocks[BODY()].code[pc as int],
    ) by {
        if pc == 0 {
        } else if pc == 1 {
        } else if pc == 2 {
        } else if pc == 3 {
        } else if pc == 4 {
        } else {
            assert(pc == 5);
        }
    }
    assert(block_ok_line(prog, BODY()));
    // clause: a `multi` continuation can resume two times
    let csig = prog.blocks[CLAUSE()].sig;
    let c0 = ss_line(prog, CLAUSE(), 0);
    let c1 = ss_line(prog, CLAUSE(), 1);
    assert(c0 == SS { env: seq![], lin: Map::empty(), k: true });
    assert(c1 == c0);
    assert(!any_mode(prog, c0.env, Mode::Once));
    assert(!any_mode(prog, c0.env, Mode::Fail));
    assert(!any_mode(prog, c0.env, Mode::Multi));
    assert(instr_ok_line(prog, csig, c0, Instr::Resume));
    assert forall|pc: nat| pc < prog.blocks[CLAUSE()].code.len() implies #[trigger] instr_ok_line(
        prog,
        csig,
        ss_line(prog, CLAUSE(), pc),
        prog.blocks[CLAUSE()].code[pc as int],
    ) by {
        if pc == 0 {
        } else if pc == 1 {
        } else {
            assert(pc == 2);
        }
    }
    assert(block_ok_line(prog, CLAUSE()));
    lemma_check_line(prog);
}

// ---------------------------------------------------------------------------
// Linear values (W0302 of a linear value, W0502 of a linear `once` closure)
// ---------------------------------------------------------------------------

/// A use of the linear value in `slot` that keeps it: the value is consumed
/// and acquired again, with the `on abort` flag `on_abort` of its type.
pub open spec fn lin_use_kept(slot: Slot, on_abort: bool) -> Seq<Instr> {
    seq![Instr::Consume { slot }, Instr::Acquire { slot, on_abort }]
}

/// `let tx = begin(); read tx; rollback(tx)` for a linear `tx` with no
/// `on abort`: `acquire tx ; consume tx ; acquire tx ; consume tx ;
/// return`.
pub open spec fn p_lin_kept() -> Prog {
    p_main(seq![Instr::Acquire { slot: 0, on_abort: false }] + lin_use_kept(0, false) + seq![
        Instr::Consume { slot: 0 },
        Instr::Return,
    ])
}

/// The checker accepts a use that keeps a linear value, then its move.
pub proof fn example_lin_kept_accepted()
    ensures
        check(p_lin_kept()),
{
    let prog = p_lin_kept();
    let code = prog.blocks[0].code;
    assert(code =~= seq![
        Instr::Acquire { slot: 0, on_abort: false },
        Instr::Consume { slot: 0 },
        Instr::Acquire { slot: 0, on_abort: false },
        Instr::Consume { slot: 0 },
        Instr::Return,
    ]);
    let one = Map::<Slot, bool>::empty().insert(0, false);
    assert(ss_line(prog, 0, 0) == SS { env: seq![], lin: Map::empty(), k: false });
    assert(ss_line(prog, 0, 1).lin =~= one);
    assert(ss_line(prog, 0, 2).lin =~= Map::<Slot, bool>::empty());
    assert(ss_line(prog, 0, 3).lin =~= one);
    assert(ss_line(prog, 0, 4).lin =~= Map::<Slot, bool>::empty());
    assert forall|pc: nat| pc < code.len() implies #[trigger] instr_ok_line(
        prog,
        prog.blocks[0].sig,
        ss_line(prog, 0, pc),
        code[pc as int],
    ) by {
        if pc == 0 {
        } else if pc == 1 {
        } else if pc == 2 {
        } else if pc == 3 {
        } else {
            assert(pc == 4);
        }
    }
    assert(block_ok_line(prog, 0));
    assert(prog.blocks.dom() =~= set![0nat]);
    lemma_check_line(prog);
}

/// `let tx = begin(); rollback(tx); read tx` for a linear `tx`: `acquire
/// tx ; consume tx ;` then the use that keeps it, `return`.
pub open spec fn p_lin_moved_kept() -> Prog {
    p_main(seq![Instr::Acquire { slot: 0, on_abort: false }, Instr::Consume { slot: 0 }] + lin_use_kept(0, false)
        + seq![Instr::Consume { slot: 0 }, Instr::Return])
}

/// The checker rejects a use that keeps a linear value after its move:
/// the `Consume` of the use finds an empty slot.
pub proof fn example_lin_moved_kept_rejected()
    ensures
        !check(p_lin_moved_kept()),
{
    let prog = p_lin_moved_kept();
    let code = prog.blocks[0].code;
    assert(code =~= seq![
        Instr::Acquire { slot: 0, on_abort: false },
        Instr::Consume { slot: 0 },
        Instr::Consume { slot: 0 },
        Instr::Acquire { slot: 0, on_abort: false },
        Instr::Consume { slot: 0 },
        Instr::Return,
    ]);
    assert(ss_line(prog, 0, 0) == SS { env: seq![], lin: Map::empty(), k: false });
    assert(ss_line(prog, 0, 1).lin =~= Map::<Slot, bool>::empty().insert(0, false));
    assert(ss_line(prog, 0, 2).lin =~= Map::<Slot, bool>::empty());
    assert(!instr_ok_line(prog, prog.blocks[0].sig, ss_line(prog, 0, 2), prog.blocks[0].code[2]));
    assert(!block_ok_line(prog, 0));
    lemma_reject_line(prog, 0);
}

// ---------------------------------------------------------------------------
// A value that a call holds across a `multi` operation (W0503)
// ---------------------------------------------------------------------------

/// The callee block of `p_borrow_call`.
pub open spec fn CALLEE() -> BlockId {
    3
}

/// `fn hold_ref(x: &Frame) / E { E.op(); x.buf[0] }` and its caller, which
/// passes a reference into the `!Move` value `f` (the third rule of
/// W0503):
///
/// ```text
/// main:   handle E { op => clause } in body ; return
/// body:   acquire f ; call hold_ref(E) ; consume f ; return
/// hold:   perform E.op ; return
/// clause: resume ; resume ; return
/// ```
///
/// The call takes no value from the frame: the frame holds the token of
/// `f` while the callee can copy it.
pub open spec fn p_borrow_call() -> Prog {
    let call = Instr::Call { block: CALLEE(), caps: seq![0nat], moves: seq![] };
    Prog {
        effs: map![E() => seq![Mode::Multi]],
        blocks: map![
            MAIN() => Block { sig: Sig { caps: seq![], rets: seq![], kmode: None, lins: seq![], rups: None, kept: seq![], stops: seq![], near: false }, code: main_ok() },
            BODY() => Block {
                sig: Sig { caps: seq![E()], rets: seq![], kmode: None, lins: seq![], rups: None, kept: seq![], stops: seq![], near: false },
                code: seq![Instr::Acquire { slot: 0, on_abort: true }, call, Instr::Consume { slot: 0 }, Instr::Return],
            },
            CLAUSE() => Block { sig: Sig { caps: seq![], rets: seq![], kmode: Some(Mode::Multi), lins: seq![], rups: None, kept: seq![], stops: seq![], near: false }, code: clause_twice() },
            CALLEE() => Block {
                sig: Sig { caps: seq![E()], rets: seq![], kmode: None, lins: seq![], rups: None, kept: seq![], stops: seq![], near: false },
                code: seq![Instr::Perform { cap: 0, op: 0 }, Instr::Return],
            },
        ],
        main: MAIN(),
    }
}

/// The checker rejects a token that a call holds across a `multi`
/// operation of the callee: the multi rule at the call.
pub proof fn example_borrow_call_rejected()
    ensures
        !check(p_borrow_call()),
{
    let prog = p_borrow_call();
    let sig = prog.blocks[BODY()].sig;
    let b1 = ss_line(prog, BODY(), 1);
    assert(b1.lin.contains_key(0));
    let i = prog.blocks[BODY()].code[1];
    assert(i == Instr::Call { block: CALLEE(), caps: seq![0nat], moves: seq![] });
    let after = post(prog, sig, b1, i);
    assert(after.lin =~= b1.lin);
    assert(after.lin.contains_key(0));
    assert(!all_many(sig, after));
    assert(has_mode(prog, prog.blocks[CALLEE()].sig.caps[0], Mode::Multi)) by {
        assert(prog.effs[E()][0] == Mode::Multi);
    }
    assert(any_mode(prog, prog.blocks[CALLEE()].sig.caps, Mode::Multi));
    assert(!susp_ok(prog, sig, after, prog.blocks[CALLEE()].sig.caps, stops_only(sig, seq![0nat])));
    assert(!instr_ok_line(prog, sig, b1, i));
    assert(!block_ok_line(prog, BODY()));
    lemma_reject_line(prog, BODY());
}

} // verus!

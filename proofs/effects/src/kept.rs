//! # Where a frame with a kept value waits (`inv_c`)
//!
//! A handled body can hold a value of its handle site in a kept slot
//! (`Sig::kept`). At a suspension point that passes up only stop
//! capabilities (`Sig::stops`), such a value needs no `on abort`
//! (`kept_abortable`): an abort there stops at the handler of a stop
//! capability, and the unwinder gives the value back to its site
//! (`step_unwind_keep`). `inv_c` says that this is so for
//! each frame that waits for an abort (pending, or in a fresh continuation):
//! * its block is not inert: it performed, or it passed up a capability;
//! * if a live value has no `on abort`, the base of its sequence (the first
//!   pending frame, or frame 0 of the continuation) is the handler frame of
//!   a stop capability of the frame (`stop_base`);
//! * a fresh continuation that it holds has no frame with a live value with
//!   no `on abort`. The clauses of the handler of a stop capability are
//!   inert, so such a clause never waits for an abort while it holds the
//!   continuation of the body.

use vstd::prelude::*;
use super::model::*;
use super::checker::*;
use super::scope::*;
use super::scope_steps::*;
use super::own::*;
use super::own_steps::*;
use super::near::*;

verus! {

/// The frame at the base of the sequence of position `p`: the first pending
/// frame, or frame 0 of a continuation.
pub open spec fn base_of(s: State, p: Pos) -> Frame {
    match p {
        Pos::Pnd(_) => s.pending[0],
        Pos::Knt(k, _) => s.konts[k].frames[0],
        Pos::Stk(_) => s.stack[0],
    }
}

/// Each code frame of `fr` has `on abort` for each live value.
pub open spec fn all_safe(prog: Prog, fr: Seq<Frame>) -> bool {
    forall|i: int| 0 <= i < fr.len() && #[trigger] fr[i] is Code ==> all_abortable(ss_of(prog, fr[i]->Code_0))
}

/// The conditions on the code frame at the owning position `p` that waits
/// for an abort.
pub open spec fn wait_ok(prog: Prog, s: State, p: Pos) -> bool {
    let f = cf_at(s, p);
    &&& !inert(prog, f.block)
    &&& !all_abortable(ss_of(prog, f)) ==> stop_base(prog, f, base_of(s, p))
    &&& holds_fresh(s, f) ==> all_safe(prog, s.konts[f.k->0].frames)
}

/// The invariant of the frames that wait for an abort.
pub open spec fn inv_c(prog: Prog, s: State) -> bool {
    forall|p: Pos| #[trigger] ocode(s, p) && !(p is Stk) ==> wait_ok(prog, s, p)
}

/// The initial state satisfies `inv_c`: no frame waits.
pub proof fn lemma_c_init(prog: Prog)
    ensures
        inv_c(prog, init(prog)),
{
}

/// `inv_c` survives a step that changes neither the pending list nor the
/// continuations.
pub proof fn lemma_c_same(prog: Prog, s: State, s2: State)
    requires
        inv_c(prog, s),
        s2.pending == s.pending,
        s2.konts == s.konts,
    ensures
        inv_c(prog, s2),
{
    assert forall|p: Pos| #[trigger] ocode(s2, p) && !(p is Stk) implies wait_ok(prog, s2, p) by {
        assert(ocode(s, p));
        assert(cf_at(s2, p) == cf_at(s, p));
        assert(wait_ok(prog, s, p));
    }
}

/// A frame with a live value with no `on abort` that keeps the rules of
/// `inv_b` has kept slots.
pub proof fn lemma_loose_kept(prog: Prog, s: State, f: CFrame, full: bool)
    requires
        frame_good(prog, s, f, full, true),
        !all_abortable(ss_of(prog, f)),
    ensures
        sig_of(prog, f).kept.len() > 0,
{
    let sl = choose|sl: Slot| #[trigger] ss_of(prog, f).lin.contains_key(sl) && !ss_of(prog, f).lin[sl];
    assert(is_kept(sig_of(prog, f), sl));
}

/// A frame whose suspension point passes up a capability has a block that
/// is not inert.
pub proof fn lemma_up_not_inert(prog: Prog, f: CFrame, h: HId)
    requires
        suspended(prog, f),
        up_has(prog, f, h),
    ensures
        !inert(prog, f.block),
{
    let code = prog.blocks[f.block].code;
    let pc = f.pc - 1;
    match susp_instr(prog, f) {
        Instr::Call { caps, .. } => {
            let jj = choose|jj: int| 0 <= jj < caps.len() && f.env[#[trigger] caps[jj] as int] == h;
            assert(code[pc] is Call && code[pc]->Call_caps.len() != 0);
        },
        Instr::Handle { .. } => {
            assert(code[pc] is Handle);
        },
        Instr::Resume => {
            assert(code[pc] is Resume);
        },
        _ => {},
    }
}

/// A frame of the stack whose fresh continuation holds a frame with a live
/// value with no `on abort` is a clause of an inert handler, so its block
/// is inert.
pub proof fn lemma_fresh_safe(prog: Prog, s: State, g: CFrame)
    requires
        check(prog),
        inv_a(prog, s),
        inv_b(prog, s),
        inv_c(prog, s),
        cf_ok(prog, s, g),
        holds_fresh(s, g),
        !inert(prog, g.block),
    ensures
        all_safe(prog, s.konts[g.k->0].frames),
{
    let kid = g.k->0;
    let fr = s.konts[kid].frames;
    assert forall|i: int| 0 <= i < fr.len() && #[trigger] fr[i] is Code implies all_abortable(
        ss_of(prog, fr[i]->Code_0),
    ) by {
        let b = fr[i]->Code_0;
        if !all_abortable(ss_of(prog, b)) {
            let q = Pos::Knt(kid, i as nat);
            assert(ocode(s, q));
            assert(cf_at(s, q) == b);
            assert(pos_ok(prog, s, q));
            lemma_loose_kept(prog, s, b, true);
            assert(wait_ok(prog, s, q));
            assert(stop_base(prog, b, fr[0]));
            let jj = choose|jj: int|
                #[trigger] is_stop(prog.blocks[b.block].sig, jj) && jj < b.env.len() && b.env[jj] == fr[0]->Handler_0;
            assert(kont_ok(prog, s, s.konts[kid]));
            assert(frame_ok(prog, s, fr[i]));
            assert(kept_link(prog, s, b));
            assert(is_stop(sig_of(prog, b), jj));
            assert(k_link(prog, s, g));
            let hi = s.hinfo[b.env[jj]];
            assert(clause_of(hi, g.block));
            let o = choose|o: int| 0 <= o < hi.clauses.len() && #[trigger] hi.clauses[o] == g.block;
            assert(inert(prog, hi.clauses[o]));
        }
    }
}

/// The frames that a perform through capability `c` of the top frame
/// captures from handler frame `j` wait as `inv_c` asks, with handler frame
/// `j` as their base.
pub proof fn lemma_captured_wait(prog: Prog, s: State, cap: nat, op: nat, j: int)
    requires
        check(prog),
        inv_a(prog, s),
        inv_b(prog, s),
        inv_c(prog, s),
        inv_n(prog, s),
        at_instr(prog, s),
        instr_at(prog, tf(s)) == (Instr::Perform { cap, op }),
        perform_ok_dyn(prog, s, cap, op, j),
        !near_at(prog, s, cap, op, j),
    ensures
        forall|m: int|
            j < m < s.stack.len() && #[trigger] captured(s, j)[m - j] is Code ==> {
                let g = captured(s, j)[m - j]->Code_0;
                &&& !inert(prog, g.block)
                &&& !all_abortable(ss_of(prog, g)) ==> stop_base(prog, g, s.stack[j])
                &&& holds_fresh(s, g) ==> all_safe(prog, s.konts[g.k->0].frames)
                &&& k_known(s, g)
            },
{
    let f = tf(s);
    let st = s.stack;
    let t = st.len() - 1;
    let c = f.env[cap as int];
    let mode = op_mode(prog, s, c, op);
    lemma_top_ok(prog, s);
    lemma_instr_ok(prog, f);
    lemma_capture_rules(prog, s, cap, op, j);
    lemma_captured_index(s, j);
    lemma_b_pos_facts(prog, s);
    assert(is_handler(st[j], c));
    assert forall|m: int| j < m < s.stack.len() && #[trigger] captured(s, j)[m - j] is Code implies {
        let g = captured(s, j)[m - j]->Code_0;
        &&& !inert(prog, g.block)
        &&& !all_abortable(ss_of(prog, g)) ==> stop_base(prog, g, s.stack[j])
        &&& holds_fresh(s, g) ==> all_safe(prog, s.konts[g.k->0].frames)
        &&& k_known(s, g)
    } by {
        let q = Pos::Stk(m as nat);
        assert(ocode(s, q));
        assert(pos_ok(prog, s, q));
        if m < t {
            let g = st[m]->Code_0;
            assert(captured(s, j)[m - j] == st[m]);
            assert(code_susp(prog, st, m));
            assert(frame_ok(prog, s, st[m]));
            assert(!idle_fr(prog, st[t]));
            assert(scope_at(prog, s, st, m, t));
            assert(reaches(s, st[t], c));
            if hid_in(st, m + 1, t, c) {
                let m2 = choose|m2: int| m + 1 <= m2 < t && 0 <= m2 < st.len() && #[trigger] is_handler(st[m2], c);
                assert(!is_handler(st[m2], c));
            }
            assert(up_has(prog, g, c));
            lemma_up_not_inert(prog, g, c);
            if mode == Mode::Multi {
                assert(all_many(sig_of(prog, g), ss_of(prog, g)));
            }
            assert(cf_at(s, q) == g);
            if holds_fresh(s, g) {
                lemma_fresh_safe(prog, s, g);
            }
        } else {
            let g = adv(f);
            assert(captured(s, j)[m - j] == Frame::Code(g));
            assert(prog.blocks[g.block].code[g.pc - 1] is Perform);
            assert(ss_of(prog, g) == ss_of(prog, f));
            if mode == Mode::Multi {
                assert(all_many(sig_of(prog, f), ss_of(prog, f)));
            }
            assert(cf_at(s, q) == f);
            if holds_fresh(s, g) {
                assert(holds_fresh(s, f));
                lemma_fresh_safe(prog, s, f);
            }
        }
    }
}

/// `inv_c` survives a perform.
pub proof fn lemma_c_perform(prog: Prog, s: State, s2: State)
    requires
        check(prog),
        inv_a(prog, s),
        inv_b(prog, s),
        inv_c(prog, s),
        inv_n(prog, s),
        step_perform(prog, s, s2),
    ensures
        inv_c(prog, s2),
{
    match instr_at(prog, tf(s)) {
        Instr::Perform { cap, op } => {
            let j = choose|j: int|
                #[trigger] perform_ok_dyn(prog, s, cap, op, j) && !near_at(prog, s, cap, op, j) && s2 == do_perform(
                    prog,
                    s,
                    tf(s).env[cap as int],
                    op,
                    j,
                );
            let kn = s.next_k;
            let kf = captured(s, j);
            lemma_captured_wait(prog, s, cap, op, j);
            lemma_captured_index(s, j);
            assert(inv_a(prog, s));
            assert(!s.konts.contains_key(kn));
            assert forall|p: Pos| #[trigger] ocode(s2, p) && !(p is Stk) implies wait_ok(prog, s2, p) by {
                match p {
                    Pos::Knt(k, m) => {
                        if k == kn {
                            assert(s2.konts[kn].frames == kf);
                            let mm = m + j;
                            assert(kf[mm - j] is Code);
                            let g = kf[mm - j]->Code_0;
                            assert(cf_at(s2, p) == g);
                            assert(m > 0) by {
                                assert(kf[0] == s.stack[j]);
                            }
                            assert(k_known(s, g));
                            if holds_fresh(s2, g) {
                                assert(g.k->0 != kn);
                                assert(holds_fresh(s, g));
                            }
                        } else {
                            assert(ocode(s, p));
                            assert(cf_at(s2, p) == cf_at(s, p));
                            assert(wait_ok(prog, s, p));
                            let g = cf_at(s, p);
                            if holds_fresh(s2, g) {
                                assert(k_known(s, g)) by {
                                    lemma_b_pos_facts(prog, s);
                                }
                                assert(g.k->0 != kn);
                            }
                        }
                    },
                    _ => {},
                }
            }
        },
        _ => {},
    }
}

/// `inv_c` survives a cancellation.
pub proof fn lemma_c_cancel(prog: Prog, s: State, s2: State)
    requires
        check(prog),
        inv_a(prog, s),
        inv_b(prog, s),
        inv_c(prog, s),
        inv_n(prog, s),
        step_cancel(prog, s, s2),
    ensures
        inv_c(prog, s2),
{
    match instr_at(prog, tf(s)) {
        Instr::Perform { cap, op } => {
            let j = choose|j: int| #[trigger] perform_ok_dyn(prog, s, cap, op, j) && !near_at(prog, s, cap, op, j) && s2 == do_cancel(s, j);
            let kf = captured(s, j);
            lemma_captured_wait(prog, s, cap, op, j);
            lemma_captured_index(s, j);
            assert(s.pending.len() == 0);
            assert(s2.pending =~= kf);
            assert forall|p: Pos| #[trigger] ocode(s2, p) && !(p is Stk) implies wait_ok(prog, s2, p) by {
                match p {
                    Pos::Pnd(m) => {
                        let mm = m + j;
                        assert(kf[mm - j] is Code);
                        let g = kf[mm - j]->Code_0;
                        assert(cf_at(s2, p) == g);
                        assert(base_of(s2, p) == kf[0]);
                        assert(kf[0] == s.stack[j]);
                        assert(m > 0);
                    },
                    Pos::Knt(k, m) => {
                        assert(ocode(s, p));
                        assert(cf_at(s2, p) == cf_at(s, p));
                        assert(wait_ok(prog, s, p));
                    },
                    _ => {},
                }
            }
        },
        _ => {},
    }
}

/// `inv_c` survives a return that drops a fresh continuation: its frames
/// go to the pending list, with the same base.
pub proof fn lemma_c_return_drop(prog: Prog, s: State, s2: State)
    requires
        inv_a(prog, s),
        inv_b(prog, s),
        inv_c(prog, s),
        step_return(prog, s, s2),
        holds_fresh(s, tf(s)),
    ensures
        inv_c(prog, s2),
{
    let f = tf(s);
    let kid = f.k->0;
    let kf = s.konts[kid].frames;
    assert(s.pending.len() == 0);
    assert(s2.pending =~= kf);
    assert forall|p: Pos| #[trigger] ocode(s2, p) && !(p is Stk) implies wait_ok(prog, s2, p) by {
        match p {
            Pos::Pnd(m) => {
                let q = Pos::Knt(kid, m);
                assert(ocode(s, q));
                assert(cf_at(s2, p) == cf_at(s, q));
                assert(wait_ok(prog, s, q));
                assert(base_of(s2, p) == base_of(s, q));
                let g = cf_at(s, q);
                if holds_fresh(s2, g) {
                    assert(g.k->0 != kid);
                    assert(holds_fresh(s, g));
                }
            },
            Pos::Knt(k, m) => {
                assert(k != kid);
                assert(ocode(s, p));
                assert(cf_at(s2, p) == cf_at(s, p));
                assert(wait_ok(prog, s, p));
                let g = cf_at(s, p);
                if holds_fresh(s2, g) {
                    assert(g.k->0 != kid);
                    assert(holds_fresh(s, g));
                }
            },
            _ => {},
        }
    }
}

/// `inv_c` survives a resume: the continuation leaves the owning positions
/// or stays the same.
pub proof fn lemma_c_resume(prog: Prog, s: State, s2: State)
    requires
        inv_c(prog, s),
        step_resume(prog, s, s2),
    ensures
        inv_c(prog, s2),
{
    let kid = tf(s).k->0;
    assert forall|p: Pos| #[trigger] ocode(s2, p) && !(p is Stk) implies wait_ok(prog, s2, p) by {
        match p {
            Pos::Knt(k, m) => {
                assert(k != kid);
                assert(ocode(s, p));
                assert(cf_at(s2, p) == cf_at(s, p));
                assert(wait_ok(prog, s, p));
                let g = cf_at(s, p);
                if holds_fresh(s2, g) {
                    assert(g.k->0 != kid);
                    assert(holds_fresh(s, g));
                }
            },
            _ => {},
        }
    }
}

/// `inv_c` survives a step of the unwinder that changes only the slots of
/// the top pending frame, or removes it.
pub proof fn lemma_c_pending_top(prog: Prog, s: State, s2: State)
    requires
        inv_c(prog, s),
        s.pending.len() > 0,
        s2.konts == s.konts,
        s2.stack == s.stack,
        s2.pending.len() == s.pending.len() || s2.pending == s.pending.drop_last(),
        forall|i: int| 0 <= i < s2.pending.len() - 1 ==> s2.pending[i] == s.pending[i],
        s2.pending.len() == s.pending.len() ==> s.pending.last() is Code && s2.pending.last() is Code && ({
            let f = s.pending.last()->Code_0;
            let f2 = s2.pending.last()->Code_0;
            f2.block == f.block && f2.pc == f.pc && f2.env == f.env && f2.k == f.k
        }),
    ensures
        inv_c(prog, s2),
{
    let l = s.pending.len() - 1;
    assert forall|p: Pos| #[trigger] ocode(s2, p) && !(p is Stk) implies wait_ok(prog, s2, p) by {
        assert(ocode(s, p));
        assert(wait_ok(prog, s, p));
        match p {
            Pos::Pnd(i) => {
                if s2.pending.len() == s.pending.len() && i == l {
                    if l == 0 {
                        assert(!stop_base(prog, cf_at(s, p), base_of(s, p)));
                    } else {
                        assert(base_of(s2, p) == base_of(s, p));
                    }
                } else {
                    assert(s2.pending[i as int] == s.pending[i as int]);
                    assert(base_of(s2, p) == base_of(s, p));
                }
            },
            _ => {},
        }
    }
}

/// `inv_c` survives an unwinder drop: the frames of the dropped
/// continuation have `on abort` for each live value.
pub proof fn lemma_c_unwind_drop(prog: Prog, s: State, s2: State)
    requires
        inv_b(prog, s),
        inv_c(prog, s),
        step_unwind_drop(s, s2),
    ensures
        inv_c(prog, s2),
{
    let f = pf(s);
    let l = (s.pending.len() - 1) as nat;
    let kid = f.k->0;
    let kf = s.konts[kid].frames;
    let ptop = Pos::Pnd(l);
    let f1 = CFrame { k: None, ..f };
    assert(ocode(s, ptop));
    assert(wait_ok(prog, s, ptop));
    assert(all_safe(prog, kf));
    assert forall|i: int| 0 <= i < l implies s2.pending[i] == s.pending[i] by {}
    assert(s2.pending[l as int] == Frame::Code(f1));
    assert forall|m: int| 0 <= m < kf.len() implies s2.pending[l + 1 + m] == kf[m] by {}
    assert forall|p: Pos| #[trigger] ocode(s2, p) && !(p is Stk) implies wait_ok(prog, s2, p) by {
        match p {
            Pos::Pnd(i) => {
                if i < l {
                    let q = p;
                    assert(ocode(s, q));
                    assert(cf_at(s2, p) == cf_at(s, q));
                    assert(wait_ok(prog, s, q));
                    assert(base_of(s2, p) == base_of(s, q));
                    let g = cf_at(s, q);
                    if holds_fresh(s2, g) {
                        assert(g.k->0 != kid);
                        assert(holds_fresh(s, g));
                    }
                } else if i == l {
                    assert(cf_at(s2, p) == f1);
                    assert(ss_of(prog, f1) == ss_of(prog, f));
                    if l > 0 {
                        assert(base_of(s2, p) == base_of(s, ptop));
                    }
                } else {
                    let m = (i - l - 1) as nat;
                    let q = Pos::Knt(kid, m);
                    assert(ocode(s, q));
                    assert(cf_at(s2, p) == cf_at(s, q));
                    assert(wait_ok(prog, s, q));
                    let g = cf_at(s, q);
                    assert(kf[m as int] is Code);
                    assert(all_abortable(ss_of(prog, g)));
                    if holds_fresh(s2, g) {
                        assert(g.k->0 != kid);
                        assert(holds_fresh(s, g));
                    }
                }
            },
            Pos::Knt(k, m) => {
                assert(k != kid);
                assert(ocode(s, p));
                assert(cf_at(s2, p) == cf_at(s, p));
                assert(wait_ok(prog, s, p));
                let g = cf_at(s, p);
                if holds_fresh(s2, g) {
                    assert(g.k->0 != kid);
                    assert(holds_fresh(s, g));
                }
            },
            _ => {},
        }
    }
}

/// Every step keeps `inv_c`.
pub proof fn lemma_c_step(prog: Prog, s: State, s2: State)
    requires
        check(prog),
        inv_a(prog, s),
        inv_b(prog, s),
        inv_c(prog, s),
        inv_n(prog, s),
        step(prog, s, s2),
    ensures
        inv_c(prog, s2),
{
    if step_perform(prog, s, s2) {
        lemma_c_perform(prog, s, s2);
    } else if step_cancel(prog, s, s2) {
        lemma_c_cancel(prog, s, s2);
    } else if step_near(prog, s, s2) {
        lemma_c_near(prog, s, s2);
    } else if step_resume(prog, s, s2) {
        lemma_c_resume(prog, s, s2);
    } else if step_return(prog, s, s2) && holds_fresh(s, tf(s)) {
        lemma_c_return_drop(prog, s, s2);
    } else if step_unwind_drop(s, s2) {
        lemma_c_unwind_drop(prog, s, s2);
    } else if step_unwind_pop(s, s2) {
        lemma_c_pending_top(prog, s, s2);
    } else if step_unwind_abort(s, s2) {
        let sl = choose|sl: Slot|
            #[trigger] max_slot(pf(s).slots, sl) && slot_live(s, pf(s), sl) && s.res[pf(s).slots[sl]].on_abort
                && s2 == do_abort(s, sl);
        lemma_c_pending_top(prog, s, s2);
    } else if step_unwind_keep(prog, s, s2) {
        let sl = choose|sl: Slot|
            #[trigger] max_slot(pf(s).slots, sl) && slot_live(s, pf(s), sl) && releasable(prog, s, pf(s), sl)
                && s2 == do_release(s, sl);
        lemma_c_pending_top(prog, s, s2);
    } else if step_handle(prog, s, s2) {
        match instr_at(prog, tf(s)) {
            Instr::Handle { eff, clauses, body, moves } => {
                lemma_c_same(prog, s, s2);
            },
            _ => {},
        }
    } else if step_call(prog, s, s2) {
        match instr_at(prog, tf(s)) {
            Instr::Call { block, caps, moves } => {
                lemma_c_same(prog, s, s2);
            },
            _ => {},
        }
    } else if step_goto(prog, s, s2) {
        let targets = instr_at(prog, tf(s))->Goto_targets;
        let i = choose|i: int| 0 <= i < targets.len() && s2 == do_goto(s, #[trigger] targets[i]);
        lemma_c_same(prog, s, s2);
    } else {
        lemma_c_same(prog, s, s2);
    }
}

} // verus!

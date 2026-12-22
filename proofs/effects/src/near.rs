//! # Near frames (`inv_n`)
//!
//! A near block (`Sig::near`) is the handled body of a handler whose
//! clauses resume first (track P, "near capabilities"). Its last capability
//! parameter is the capability of that handler (its own capability). A
//! perform through it from the block is near (`near_at`): the machine does
//! the perform and the `resume` in one step (`step_near`), and it does not
//! cancel there. The checker then needs no abort rule at the perform.
//!
//! `inv_n` says that this is so for each near frame:
//! * the frame directly below it is the handler frame of its own
//!   capability, and the clauses of that handler resume first;
//! * this holds in the stack and in each continuation;
//! * no clause of a handler instance is near.
//!
//! So at a perform through the own capability of a near frame, the
//! perform is near (`lemma_near_of_cap`): no `step_perform` and no
//! `step_cancel` can capture the frame there.

use vstd::prelude::*;
use super::model::*;
use super::checker::*;
use super::scope::*;
use super::scope_steps::*;
use super::own::*;
use super::own_steps::*;
use super::kept::*;

verus! {

// ---------------------------------------------------------------------------
// Definitions
// ---------------------------------------------------------------------------

/// Frame `i` of `fr`, if it is a code frame of a near block, is directly
/// above the handler frame of its own capability (its last capability
/// parameter), and the clauses of that handler resume first.
pub open spec fn near_fr(prog: Prog, s: State, fr: Seq<Frame>, i: int) -> bool {
    fr[i] is Code && sig_of(prog, fr[i]->Code_0).near ==> {
        let f = fr[i]->Code_0;
        let n = sig_of(prog, f).caps.len();
        &&& 1 <= i
        &&& 1 <= n <= f.env.len()
        &&& fr[i - 1] == Frame::Handler(f.env[n - 1])
        &&& s.hinfo.contains_key(f.env[n - 1])
        &&& near_clauses(prog, s.hinfo[f.env[n - 1]].clauses)
    }
}

/// Each frame of `fr` keeps `near_fr`.
pub open spec fn seq_near(prog: Prog, s: State, fr: Seq<Frame>) -> bool {
    forall|i: int| 0 <= i < fr.len() ==> #[trigger] near_fr(prog, s, fr, i)
}

/// No clause of handler instance `hi` is near.
pub open spec fn clauses_far(prog: Prog, hi: HInfo) -> bool {
    forall|o: int| 0 <= o < hi.clauses.len() ==> !(#[trigger] prog.blocks[hi.clauses[o]]).sig.near
}

/// The invariant of the near frames.
pub open spec fn inv_n(prog: Prog, s: State) -> bool {
    &&& seq_near(prog, s, s.stack)
    &&& forall|k: KId| #[trigger] s.konts.contains_key(k) ==> seq_near(prog, s, s.konts[k].frames)
    &&& forall|h: HId| #[trigger] s.hinfo.contains_key(h) ==> clauses_far(prog, s.hinfo[h])
}

/// `s2` keeps each handler instance of `s`.
pub open spec fn hinfo_kept(s: State, s2: State) -> bool {
    forall|h: HId| #[trigger] s.hinfo.contains_key(h) ==> s2.hinfo.contains_key(h) && s2.hinfo[h] == s.hinfo[h]
}

// ---------------------------------------------------------------------------
// Sequences of frames
// ---------------------------------------------------------------------------

/// `seq_near` survives when the handler instances stay.
pub proof fn lemma_near_hinfo(prog: Prog, s: State, s2: State, fr: Seq<Frame>)
    requires
        seq_near(prog, s, fr),
        hinfo_kept(s, s2),
    ensures
        seq_near(prog, s2, fr),
{
    assert forall|i: int| 0 <= i < fr.len() implies #[trigger] near_fr(prog, s2, fr, i) by {
        assert(near_fr(prog, s, fr, i));
    }
}

/// A part of a sequence keeps `seq_near` if its first frame is not a code
/// frame of a near block.
pub proof fn lemma_near_sub(prog: Prog, s: State, fr: Seq<Frame>, a: int, b: int)
    requires
        seq_near(prog, s, fr),
        0 <= a <= b <= fr.len(),
        0 < a < b && fr[a] is Code ==> !sig_of(prog, fr[a]->Code_0).near,
    ensures
        seq_near(prog, s, fr.subrange(a, b)),
{
    let g = fr.subrange(a, b);
    if a < b {
        assert(near_fr(prog, s, fr, a));
    }
    assert forall|i: int| 0 <= i < g.len() implies #[trigger] near_fr(prog, s, g, i) by {
        assert(g[i] == fr[a + i]);
        assert(near_fr(prog, s, fr, a + i));
        if i >= 1 {
            assert(g[i - 1] == fr[a + i - 1]);
        }
    }
}

/// A push keeps `seq_near` if the new frame keeps `near_fr`.
pub proof fn lemma_near_push(prog: Prog, s: State, fr: Seq<Frame>, x: Frame)
    requires
        seq_near(prog, s, fr),
        near_fr(prog, s, fr.push(x), fr.len() as int),
    ensures
        seq_near(prog, s, fr.push(x)),
{
    let g = fr.push(x);
    assert forall|i: int| 0 <= i < g.len() implies #[trigger] near_fr(prog, s, g, i) by {
        if i < fr.len() {
            assert(g[i] == fr[i]);
            assert(near_fr(prog, s, fr, i));
            if i >= 1 {
                assert(g[i - 1] == fr[i - 1]);
            }
        }
    }
}

/// A push of a frame that is not a code frame of a near block keeps
/// `seq_near`.
pub proof fn lemma_near_push_far(prog: Prog, s: State, fr: Seq<Frame>, x: Frame)
    requires
        seq_near(prog, s, fr),
        x is Code ==> !sig_of(prog, x->Code_0).near,
    ensures
        seq_near(prog, s, fr.push(x)),
{
    assert(fr.push(x)[fr.len() as int] == x);
    lemma_near_push(prog, s, fr, x);
}

/// Two sequences in a row keep `seq_near` if the second one starts with a
/// handler frame.
pub proof fn lemma_near_cat(prog: Prog, s: State, fr: Seq<Frame>, g: Seq<Frame>)
    requires
        seq_near(prog, s, fr),
        seq_near(prog, s, g),
        g.len() > 0 ==> g[0] is Handler,
    ensures
        seq_near(prog, s, fr + g),
{
    let h = fr + g;
    assert forall|i: int| 0 <= i < h.len() implies #[trigger] near_fr(prog, s, h, i) by {
        if i < fr.len() {
            assert(h[i] == fr[i]);
            assert(near_fr(prog, s, fr, i));
            if i >= 1 {
                assert(h[i - 1] == fr[i - 1]);
            }
        } else {
            let m = i - fr.len();
            assert(h[i] == g[m]);
            assert(near_fr(prog, s, g, m));
            if m >= 1 {
                assert(h[i - 1] == g[m - 1]);
            }
        }
    }
}

/// `f2` has the block of `f` and an environment that extends the one of `f`.
pub open spec fn env_ext(f: CFrame, f2: CFrame) -> bool {
    &&& f2.block == f.block
    &&& f.env.len() <= f2.env.len()
    &&& forall|m: int| 0 <= m < f.env.len() ==> #[trigger] f2.env[m] == f.env[m]
}

/// A code frame replaced by one with the same block and an environment
/// that extends its own keeps `seq_near`.
pub proof fn lemma_near_upd(prog: Prog, s: State, fr: Seq<Frame>, i: int, f2: CFrame)
    requires
        seq_near(prog, s, fr),
        0 <= i < fr.len(),
        fr[i] is Code,
        env_ext(fr[i]->Code_0, f2),
    ensures
        seq_near(prog, s, fr.update(i, Frame::Code(f2))),
{
    let g = fr.update(i, Frame::Code(f2));
    let f = fr[i]->Code_0;
    assert forall|m: int| 0 <= m < g.len() implies #[trigger] near_fr(prog, s, g, m) by {
        assert(near_fr(prog, s, fr, m));
        if m == i {
            if sig_of(prog, f2).near {
                let n = sig_of(prog, f).caps.len();
                assert(f2.env[n - 1] == f.env[n - 1]);
                assert(g[m - 1] == fr[m - 1]);
            }
        } else if m >= 1 {
            if m - 1 == i {
                assert(g[m - 1] is Code);
                assert(fr[m - 1] is Code);
            } else {
                assert(g[m - 1] == fr[m - 1]);
            }
        }
    }
}

/// The frames that a perform captures from handler frame `j` keep
/// `seq_near`.
pub proof fn lemma_near_captured(prog: Prog, s: State, j: int)
    requires
        seq_near(prog, s, s.stack),
        top_code(s),
        0 <= j < s.stack.len() - 1,
        s.stack[j] is Handler,
    ensures
        seq_near(prog, s, captured(s, j)),
{
    let st = s.stack;
    let t = st.len() - 1;
    let st2 = st.update(t, Frame::Code(adv(tf(s))));
    lemma_near_upd(prog, s, st, t, adv(tf(s)));
    assert(st2[j] == st[j]);
    lemma_near_sub(prog, s, st2, j, st2.len() as int);
    assert(captured(s, j) =~= st2.subrange(j, st2.len() as int));
}

// ---------------------------------------------------------------------------
// The perform through the own capability
// ---------------------------------------------------------------------------

/// A perform through the own capability of a near frame, of a `once`
/// operation, is near.
pub proof fn lemma_near_of_cap(prog: Prog, s: State, cap: nat, op: nat, j: int)
    requires
        inv_a(prog, s),
        inv_n(prog, s),
        at_instr(prog, s),
        perform_ok_dyn(prog, s, cap, op, j),
        near_cap(sig_of(prog, tf(s)), cap as int),
        op_mode(prog, s, tf(s).env[cap as int], op) == Mode::Once,
    ensures
        near_at(prog, s, cap, op, j),
{
    let st = s.stack;
    let t = st.len() - 1;
    let f = tf(s);
    let c = f.env[cap as int];
    assert(near_fr(prog, s, st, t));
    assert(st[t] == Frame::Code(f));
    let n = sig_of(prog, f).caps.len();
    assert(n - 1 == cap);
    assert(st[t - 1] == Frame::Handler(c));
    assert(topmost(st, c, t - 1)) by {
        assert forall|j2: int| t - 1 < j2 < st.len() implies !#[trigger] is_handler(st[j2], c) by {
            assert(j2 == t);
        }
    }
    lemma_topmost_unique(st, c, j, t - 1);
    let hi = s.hinfo[c];
    assert(near_clauses(prog, hi.clauses));
    assert(prog.blocks[hi.clauses[op as int]].code.len() > 0);
}

// ---------------------------------------------------------------------------
// Preservation
// ---------------------------------------------------------------------------

/// The initial state satisfies `inv_n`.
pub proof fn lemma_n_init(prog: Prog)
    requires
        check(prog),
    ensures
        inv_n(prog, init(prog)),
{
    let s = init(prog);
    assert(near_fr(prog, s, s.stack, 0));
}

/// The continuation part of `inv_n` for `s2`, when each continuation of
/// `s2` is one of `s` with the same frames, or `kn` with frames `kf`.
pub proof fn lemma_n_konts(prog: Prog, s: State, s2: State, kn: KId, kf: Seq<Frame>)
    requires
        inv_n(prog, s),
        hinfo_kept(s, s2),
        seq_near(prog, s, kf),
        forall|k: KId| #[trigger] s2.konts.contains_key(k) && k != kn ==> s.konts.contains_key(k)
            && s2.konts[k].frames == s.konts[k].frames,
        s2.konts.contains_key(kn) ==> s.konts.contains_key(kn) && s2.konts[kn].frames == s.konts[kn].frames
            || s2.konts[kn].frames == kf,
    ensures
        forall|k: KId| #[trigger] s2.konts.contains_key(k) ==> seq_near(prog, s2, s2.konts[k].frames),
{
    assert forall|k: KId| #[trigger] s2.konts.contains_key(k) implies seq_near(prog, s2, s2.konts[k].frames) by {
        if k != kn || s.konts.contains_key(kn) && s2.konts[kn].frames == s.konts[kn].frames {
            assert(seq_near(prog, s, s.konts[k].frames));
            lemma_near_hinfo(prog, s, s2, s.konts[k].frames);
        } else {
            lemma_near_hinfo(prog, s, s2, kf);
        }
    }
}

/// `inv_n` for `s2` when the handler instances do not change, each
/// continuation of `s2` is one of `s` with the same frames, and the stack
/// keeps `seq_near`.
pub proof fn lemma_n_same(prog: Prog, s: State, s2: State)
    requires
        inv_n(prog, s),
        s2.hinfo == s.hinfo,
        seq_near(prog, s, s2.stack),
        forall|k: KId| #[trigger] s2.konts.contains_key(k) ==> s.konts.contains_key(k)
            && s2.konts[k].frames == s.konts[k].frames,
    ensures
        inv_n(prog, s2),
{
    assert(hinfo_kept(s, s2));
    lemma_near_hinfo(prog, s, s2, s2.stack);
    lemma_n_konts(prog, s, s2, 0, Seq::empty());
}

/// The top frame of `s` replaced by `f2`, a frame with the same block and
/// an environment that extends its own, keeps `seq_near`.
pub proof fn lemma_n_top(prog: Prog, s: State, f2: CFrame)
    requires
        inv_n(prog, s),
        top_code(s),
        env_ext(tf(s), f2),
    ensures
        seq_near(prog, s, upd_top(s, f2)),
{
    lemma_near_upd(prog, s, s.stack, s.stack.len() - 1, f2);
}

/// `f` with an environment that has more capabilities at its end.
pub proof fn lemma_env_ext_plus(f: CFrame, f2: CFrame, more: Seq<HId>)
    requires
        f2.block == f.block,
        f2.env == f.env + more,
    ensures
        env_ext(f, f2),
{
    assert forall|m: int| 0 <= m < f.env.len() implies #[trigger] f2.env[m] == f.env[m] by {}
}

/// Every step keeps `inv_n`.
pub proof fn lemma_n_step(prog: Prog, s: State, s2: State)
    requires
        check(prog),
        inv_a(prog, s),
        inv_n(prog, s),
        step(prog, s, s2),
    ensures
        inv_n(prog, s2),
{
    if step_pop(s, s2) {
        lemma_near_sub(prog, s, s.stack, 0, s.stack.len() - 1);
        assert(s2.stack =~= s.stack.subrange(0, s.stack.len() - 1));
        lemma_n_same(prog, s, s2);
    } else if step_acquire(prog, s, s2) || step_consume(prog, s, s2) || step_capture(prog, s, s2) {
        let f = tf(s);
        let f2 = s2.stack.last()->Code_0;
        assert(s2.stack == upd_top(s, f2));
        assert(env_ext(f, f2));
        lemma_n_top(prog, s, f2);
        lemma_n_same(prog, s, s2);
    } else if step_goto(prog, s, s2) {
        let targets = instr_at(prog, tf(s))->Goto_targets;
        let i = choose|i: int| 0 <= i < targets.len() && s2 == do_goto(s, #[trigger] targets[i]);
        let f2 = CFrame { pc: targets[i], ..tf(s) };
        assert(env_ext(tf(s), f2));
        lemma_n_top(prog, s, f2);
        lemma_n_same(prog, s, s2);
    } else if step_call(prog, s, s2) {
        let f = tf(s);
        lemma_top_ok(prog, s);
        lemma_instr_ok(prog, f);
        match instr_at(prog, f) {
            Instr::Call { block, caps, moves } => {
                let f2 = CFrame {
                    env: f.env + call_rets(prog, f.env, block, caps),
                    slots: remove_all(f.slots, moves),
                    ..adv(f)
                };
                let callee = CFrame {
                    block,
                    pc: 0,
                    env: call_env(f.env, caps),
                    slots: seq_map(moved_vals(f.slots, moves)),
                    k: None,
                };
                lemma_env_ext_plus(f, f2, call_rets(prog, f.env, block, caps));
                lemma_n_top(prog, s, f2);
                lemma_near_push_far(prog, s, upd_top(s, f2), Frame::Code(callee));
                assert(s2.stack == upd_top(s, f2).push(Frame::Code(callee)));
                lemma_n_same(prog, s, s2);
            },
            _ => {},
        }
    } else if step_handle(prog, s, s2) {
        let f = tf(s);
        lemma_top_ok(prog, s);
        lemma_instr_ok(prog, f);
        match instr_at(prog, f) {
            Instr::Handle { eff, clauses, body, moves } => {
                let c = s.next_h;
                let benv = f.env.push(c);
                let f2 = CFrame {
                    env: f.env + handle_rets(prog, benv, body),
                    slots: remove_all(f.slots, moves),
                    ..adv(f)
                };
                let b = CFrame { block: body, pc: 0, env: benv, slots: seq_map(moved_vals(f.slots, moves)), k: None };
                let hi = HInfo { eff, clauses, env: f.env };
                assert(!s.hinfo.contains_key(c));
                assert(hinfo_kept(s, s2));
                lemma_env_ext_plus(f, f2, handle_rets(prog, benv, body));
                lemma_n_top(prog, s, f2);
                let st1 = upd_top(s, f2);
                lemma_near_push_far(prog, s, st1, Frame::Handler(c));
                let st2 = st1.push(Frame::Handler(c));
                lemma_near_hinfo(prog, s, s2, st2);
                // the body
                assert(s2.hinfo[c] == hi);
                assert(env_typed(s, f.env, ss_of(prog, f).env));
                assert(st2.push(Frame::Code(b))[st2.len() - 1] == Frame::Handler(c));
                assert(near_fr(prog, s2, st2.push(Frame::Code(b)), st2.len() as int));
                lemma_near_push(prog, s2, st2, Frame::Code(b));
                assert(s2.stack == st2.push(Frame::Code(b)));
                // the clauses
                assert(clause_sig_ok(prog, ss_of(prog, f).env, eff, clauses));
                assert forall|h: HId| #[trigger] s2.hinfo.contains_key(h) implies clauses_far(prog, s2.hinfo[h]) by {
                    if h == c {
                        assert forall|o: int| 0 <= o < hi.clauses.len() implies !(#[trigger] prog.blocks[hi.clauses[o]]).sig.near by {
                            assert(prog.blocks.contains_key(clauses[o]));
                        }
                    }
                }
                lemma_n_konts(prog, s, s2, 0, Seq::empty());
            },
            _ => {},
        }
    } else if step_perform(prog, s, s2) || step_near(prog, s, s2) {
        let f = tf(s);
        match instr_at(prog, f) {
            Instr::Perform { cap, op } => {
                let near = step_near(prog, s, s2);
                let j = if near {
                    choose|j: int|
                        #[trigger] perform_ok_dyn(prog, s, cap, op, j) && near_at(prog, s, cap, op, j) && s2 == do_near(
                            prog,
                            s,
                            tf(s).env[cap as int],
                            op,
                            j,
                        )
                } else {
                    choose|j: int|
                        #[trigger] perform_ok_dyn(prog, s, cap, op, j) && !near_at(prog, s, cap, op, j) && s2 == do_perform(
                            prog,
                            s,
                            tf(s).env[cap as int],
                            op,
                            j,
                        )
                };
                let c = f.env[cap as int];
                let kn = s.next_k;
                let cl = clause_frame(s, c, op, kn);
                let kf = captured(s, j);
                let st = s.stack;
                assert(is_handler(st[j], c));
                assert(j < st.len() - 1);
                assert(!s.konts.contains_key(kn));
                lemma_near_captured(prog, s, j);
                lemma_near_sub(prog, s, st, 0, j);
                assert(clauses_far(prog, s.hinfo[c]));
                if near {
                    let cl1 = adv(cl);
                    lemma_near_push_far(prog, s, st.subrange(0, j), Frame::Code(cl1));
                    assert(kf[0] == st[j]);
                    lemma_near_cat(prog, s, st.subrange(0, j).push(Frame::Code(cl1)), kf);
                    let sm = do_perform(prog, s, c, op, j);
                    assert(sm.stack == st.subrange(0, j).push(Frame::Code(cl)));
                    assert(upd_top(sm, cl1) == st.subrange(0, j).push(Frame::Code(cl1)));
                    assert(s2.stack == st.subrange(0, j).push(Frame::Code(cl1)) + kf);
                    assert(s2.konts[kn].frames == kf);
                } else {
                    lemma_near_push_far(prog, s, st.subrange(0, j), Frame::Code(cl));
                    assert(s2.stack == st.subrange(0, j).push(Frame::Code(cl)));
                }
                assert(hinfo_kept(s, s2));
                lemma_near_hinfo(prog, s, s2, s2.stack);
                lemma_n_konts(prog, s, s2, kn, kf);
            },
            _ => {},
        }
    } else if step_cancel(prog, s, s2) {
        match instr_at(prog, tf(s)) {
            Instr::Perform { cap, op } => {
                let j = choose|j: int|
                    #[trigger] perform_ok_dyn(prog, s, cap, op, j) && !near_at(prog, s, cap, op, j) && s2 == do_cancel(s, j);
                lemma_near_sub(prog, s, s.stack, 0, j);
                assert(s2.stack == s.stack.subrange(0, j));
                lemma_n_same(prog, s, s2);
            },
            _ => {},
        }
    } else if step_resume(prog, s, s2) {
        let f = tf(s);
        let kid = f.k->0;
        let kt = s.konts[kid];
        assert(kont_ok(prog, s, kt));
        let f2 = adv(f);
        lemma_n_top(prog, s, f2);
        assert(seq_near(prog, s, kt.frames));
        lemma_near_cat(prog, s, upd_top(s, f2), kt.frames);
        lemma_n_same(prog, s, s2);
    } else if step_return(prog, s, s2) {
        lemma_near_sub(prog, s, s.stack, 0, s.stack.len() - 1);
        assert(s2.stack =~= s.stack.subrange(0, s.stack.len() - 1));
        lemma_n_same(prog, s, s2);
    } else if step_unwind_drop(s, s2) {
        lemma_n_same(prog, s, s2);
    } else if step_unwind_pop(s, s2) {
        lemma_n_same(prog, s, s2);
    } else if step_unwind_abort(s, s2) {
        let sl = choose|sl: Slot|
            #[trigger] max_slot(pf(s).slots, sl) && slot_live(s, pf(s), sl) && s.res[pf(s).slots[sl]].on_abort
                && s2 == do_abort(s, sl);
        lemma_n_same(prog, s, s2);
    } else {
        assert(step_unwind_keep(prog, s, s2));
        let sl = choose|sl: Slot|
            #[trigger] max_slot(pf(s).slots, sl) && slot_live(s, pf(s), sl) && releasable(prog, s, pf(s), sl)
                && s2 == do_release(s, sl);
        lemma_n_same(prog, s, s2);
    }
}


// ---------------------------------------------------------------------------
// The near step
// ---------------------------------------------------------------------------

/// The near step is a perform, then a `resume` of the clause.
pub proof fn lemma_near_mid(prog: Prog, s: State, cap: nat, op: nat, j: int)
    requires
        check(prog),
        inv_a(prog, s),
        at_instr(prog, s),
        instr_at(prog, tf(s)) == (Instr::Perform { cap, op }),
        perform_ok_dyn(prog, s, cap, op, j),
        near_at(prog, s, cap, op, j),
    ensures
        step_resume(
            prog,
            do_perform(prog, s, tf(s).env[cap as int], op, j),
            do_near(prog, s, tf(s).env[cap as int], op, j),
        ),
{
    let f = tf(s);
    let c = f.env[cap as int];
    let sm = do_perform(prog, s, c, op, j);
    let kn = s.next_k;
    let cl = clause_frame(s, c, op, kn);
    assert(sm.stack.last() == Frame::Code(cl));
    let hi = s.hinfo[c];
    assert(hinfo_ok(prog, s, hi));
    assert(clause_ok(prog, s, hi, op as int));
    assert(tf(sm) == cl);
    assert(sm.konts[kn].multi == false);
}

/// `inv_a` survives a near step: it is a perform, then a `resume`.
pub proof fn lemma_a_near(prog: Prog, s: State, s2: State)
    requires
        check(prog),
        inv_a(prog, s),
        step_near(prog, s, s2),
    ensures
        inv_a(prog, s2),
{
    match instr_at(prog, tf(s)) {
        Instr::Perform { cap, op } => {
            let j = choose|j: int|
                #[trigger] perform_ok_dyn(prog, s, cap, op, j) && near_at(prog, s, cap, op, j) && s2 == do_near(
                    prog,
                    s,
                    tf(s).env[cap as int],
                    op,
                    j,
                );
            lemma_a_perform_at(prog, s, cap, op, j);
            lemma_near_mid(prog, s, cap, op, j);
            lemma_a_resume(prog, do_perform(prog, s, tf(s).env[cap as int], op, j), s2);
        },
        _ => {},
    }
}

/// The shape of the state after a near step.
pub proof fn lemma_near_shape(prog: Prog, s: State, cap: nat, op: nat, j: int)
    requires
        check(prog),
        inv_a(prog, s),
        at_instr(prog, s),
        instr_at(prog, tf(s)) == (Instr::Perform { cap, op }),
        perform_ok_dyn(prog, s, cap, op, j),
        near_at(prog, s, cap, op, j),
    ensures
        ({
            let f = tf(s);
            let c = f.env[cap as int];
            let kn = s.next_k;
            let s2 = do_near(prog, s, c, op, j);
            let t = s.stack.len() - 1;
            let cl1 = adv(clause_frame(s, c, op, kn));
            &&& j == t - 1
            &&& s.stack[j] == Frame::Handler(c)
            &&& s2.stack.len() == s.stack.len() + 1
            &&& forall|i: int| 0 <= i < j ==> #[trigger] s2.stack[i] == s.stack[i]
            &&& s2.stack[j] == Frame::Code(cl1)
            &&& s2.stack[j + 1] == Frame::Handler(c)
            &&& s2.stack[t + 1] == Frame::Code(adv(f))
            &&& s2.pending == s.pending
            &&& s2.res == s.res
            &&& s2.hinfo == s.hinfo
            &&& !s.konts.contains_key(kn)
            &&& s2.konts == s.konts.insert(kn, Kont { frames: captured(s, j), multi: false, used: true })
        }),
{
    let f = tf(s);
    let c = f.env[cap as int];
    let kn = s.next_k;
    let sm = do_perform(prog, s, c, op, j);
    let s2 = do_near(prog, s, c, op, j);
    let t = s.stack.len() - 1;
    let cl = clause_frame(s, c, op, kn);
    let kf = captured(s, j);
    assert(is_handler(s.stack[j], c));
    assert(!s.konts.contains_key(kn));
    assert(tf(sm) == cl);
    lemma_captured_index(s, j);
    assert(s2.stack == upd_top(sm, adv(cl)) + kf);
    assert(s2.stack[j + 1] == kf[0]);
    assert(s2.stack[t + 1] == kf[1]);
    assert(s2.konts =~= s.konts.insert(kn, Kont { frames: kf, multi: false, used: true }));
}

/// `inv_b` survives a near step. The clause frame holds nothing and a used
/// continuation, and the frames above the handler frame stay on the stack.
pub proof fn lemma_b_near(prog: Prog, s: State, s2: State)
    requires
        check(prog),
        inv_a(prog, s),
        inv_b(prog, s),
        step_near(prog, s, s2),
    ensures
        inv_b(prog, s2),
{
    match instr_at(prog, tf(s)) {
        Instr::Perform { cap, op } => {
            let j = choose|j: int|
                #[trigger] perform_ok_dyn(prog, s, cap, op, j) && near_at(prog, s, cap, op, j) && s2 == do_near(
                    prog,
                    s,
                    tf(s).env[cap as int],
                    op,
                    j,
                );
            lemma_b_near_at(prog, s, cap, op, j);
        },
        _ => {},
    }
}

/// `inv_b` survives a near step with handler frame `j`.
pub proof fn lemma_b_near_at(prog: Prog, s: State, cap: nat, op: nat, j: int)
    requires
        check(prog),
        inv_a(prog, s),
        inv_b(prog, s),
        at_instr(prog, s),
        instr_at(prog, tf(s)) == (Instr::Perform { cap, op }),
        perform_ok_dyn(prog, s, cap, op, j),
        near_at(prog, s, cap, op, j),
    ensures
        inv_b(prog, do_near(prog, s, tf(s).env[cap as int], op, j)),
{
    let f = tf(s);
    let st = s.stack;
    let t = (st.len() - 1) as nat;
    let c = f.env[cap as int];
    let kn = s.next_k;
    let s2 = do_near(prog, s, c, op, j);
    let cl = clause_frame(s, c, op, kn);
    let cl1 = adv(cl);
    let f2 = adv(f);
    lemma_near_shape(prog, s, cap, op, j);
    lemma_top_ok(prog, s);
    lemma_instr_ok(prog, f);
    lemma_b_pos_facts(prog, s);
    let ptop = Pos::Stk(t);
    let pcl = Pos::Stk(j as nat);
    let pnew = Pos::Stk(t + 1);
    assert(ocode(s, ptop));
    assert(pos_ok(prog, s, ptop));
    assert(cf_at(s2, pnew) == f2);
    assert(cf_at(s2, pcl) == cl1);
    assert(ss_of(prog, f2) == ss_of(prog, f));
    // the clause frame
    let hi = s.hinfo[c];
    assert(hinfo_ok(prog, s, hi));
    assert(clause_ok(prog, s, hi, op as int));
    assert(block_ok(prog, cl.block));
    assert(ss_of(prog, cl) == entry(sig_of(prog, cl)));
    assert(code_ok(prog, cl));
    lemma_instr_ok(prog, cl);
    assert(ss_of(prog, cl1) == post(prog, sig_of(prog, cl), ss_of(prog, cl), Instr::Resume));
    assert(sig_of(prog, cl).kmode == Some(Mode::Once));
    assert(!ss_of(prog, cl1).k);
    assert(ss_of(prog, cl1).lin == Map::<Slot, bool>::empty());
    assert(s2.konts[kn].used);
    assert(hollow(s2, pcl));
    assert(frame_good(prog, s2, cl1, true, false));
    let bk = |p: Pos|
        match p {
            Pos::Stk(i) => if i == t + 1 {
                Pos::Stk(t)
            } else if i == j {
                Pos::Stk(t + 1)
            } else {
                p
            },
            _ => p,
        };
    let fw = |q: Pos|
        match q {
            Pos::Stk(i) => if i == t {
                Pos::Stk(t + 1)
            } else {
                q
            },
            _ => q,
        };
    assert forall|k: KId| #[trigger] fresh_k(s2, k) && s.konts.contains_key(k) implies fresh_k(s, k) by {}
    assert forall|k: KId| #[trigger] fresh_once(s2, k) && s.konts.contains_key(k) implies fresh_once(s, k) by {}
    assert forall|k: KId| #[trigger] fresh_k(s2, k) && !s.konts.contains_key(k) implies false && k == 0 by {}
    // positions of s2 other than the clause frame
    assert forall|p: Pos| #[trigger] ocode(s2, p) && p != pcl implies ocode(s, bk(p)) && same_hold(
        prog,
        cf_at(s, bk(p)),
        cf_at(s2, p),
    ) && fw(bk(p)) == p by {
        match p {
            Pos::Stk(i) => {
                if i == t + 1 {
                } else {
                    assert(i < j);
                    assert(frame_ok(prog, s, st[i as int]));
                }
            },
            Pos::Knt(k, m) => {
                assert(k != kn);
                assert(kont_ok(prog, s, s.konts[k]));
                assert(frame_ok(prog, s, s.konts[k].frames[m as int]));
            },
            Pos::Pnd(i) => {},
        }
    }
    assert forall|q: Pos| #[trigger] ocode(s, q) implies ocode(s2, fw(q)) && fw(q) != pcl && same_hold(
        prog,
        cf_at(s, q),
        cf_at(s2, fw(q)),
    ) by {
        match q {
            Pos::Stk(i) => {
                if i != t {
                    assert(i != j);
                    assert(i < j);
                    assert(frame_ok(prog, s, st[i as int]));
                }
            },
            Pos::Knt(k, m) => {
                assert(k != kn);
                assert(kont_ok(prog, s, s.konts[k]));
                assert(frame_ok(prog, s, s.konts[k].frames[m as int]));
            },
            Pos::Pnd(i) => {},
        }
    }
    assert forall|p: Pos, q: Pos| #[trigger] ocode(s2, p) && #[trigger] ocode(s2, q) && p != q implies bk(p) != bk(q) by {
        if p != pcl && q != pcl {
            assert(fw(bk(p)) == p);
            assert(fw(bk(q)) == q);
        }
    }
    assert forall|k2: KId, i: int, kid: KId| #[trigger] mk_at(s2, k2, i, kid) && fresh_once(s2, kid) implies s.konts.contains_key(
        kid,
    ) && (mheld(s, kid) || held_dead(prog, s, kid)) by {
        assert(k2 != kn);
        assert(mk_at(s, k2, i, kid));
        assert(kid != kn);
    }
    lemma_b_corr(prog, s, s2, bk, fw, false, pcl, 0, |p: Pos| false);
    // b_pos
    assert forall|p: Pos| #[trigger] ocode(s2, p) implies pos_ok(prog, s2, p) by {
        if p != pcl {
            let q = bk(p);
            assert(pos_ok(prog, s, q));
            let g = cf_at(s, q);
            assert(k_known(s, g));
            if g.k is Some {
                assert(g.k->0 != kn);
            }
            assert(keeps(prog, s, s2, g));
            lemma_good_move(prog, s, s2, g, cf_at(s2, p), !(q is Pnd), !(q is Stk), !(p is Pnd), !(p is Stk));
        }
    }
    lemma_order_mono(s, s2);
    lemma_multi_mono(prog, s, s2);
}

/// `inv_c` survives a near step: the new continuation is used, so its
/// frames do not wait for an abort.
pub proof fn lemma_c_near(prog: Prog, s: State, s2: State)
    requires
        check(prog),
        inv_a(prog, s),
        inv_b(prog, s),
        inv_c(prog, s),
        step_near(prog, s, s2),
    ensures
        inv_c(prog, s2),
{
    match instr_at(prog, tf(s)) {
        Instr::Perform { cap, op } => {
            let j = choose|j: int|
                #[trigger] perform_ok_dyn(prog, s, cap, op, j) && near_at(prog, s, cap, op, j) && s2 == do_near(
                    prog,
                    s,
                    tf(s).env[cap as int],
                    op,
                    j,
                );
            let kn = s.next_k;
            lemma_near_shape(prog, s, cap, op, j);
            lemma_b_pos_facts(prog, s);
            assert forall|p: Pos| #[trigger] ocode(s2, p) && !(p is Stk) implies wait_ok(prog, s2, p) by {
                match p {
                    Pos::Knt(k, m) => {
                        assert(k != kn);
                        assert(ocode(s, p));
                        assert(cf_at(s2, p) == cf_at(s, p));
                        assert(wait_ok(prog, s, p));
                        let g = cf_at(s, p);
                        if holds_fresh(s2, g) {
                            assert(k_known(s, g));
                            assert(g.k->0 != kn);
                            assert(holds_fresh(s, g));
                        }
                    },
                    _ => {},
                }
            }
        },
        _ => {},
    }
}

} // verus!

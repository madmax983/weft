//! # The structural invariant (`inv_a`)
//!
//! `inv_a` says that every frame is well typed and that capabilities are
//! lexically scoped:
//! * `based`: each capability that a stack frame can use has its handler
//!   frame below that frame (so the handler is live).
//! * `scoped`: for frames `i < i2`, a capability that frame `i2` can use and
//!   whose handler is below `i` was passed up by frame `i`.
//! * `below_h`: the frame below a handler frame passes up only capabilities
//!   that the clauses of that handler can use.
//! * `above_h`: the frame above a handler frame with a clause of `rups`
//!   (`restricted`) is a frame of a body that is quiet after each perform.
//! Continuations satisfy the same rules, relative to their clause frame.
//!
//! A frame at a pc that can only return is idle (`idle`). `scoped`, `based`
//! and `based_k` count only a frame with a frame at or above it that is not
//! idle: idle frames and handler frames with no other frame above them use
//! no capability. A continuation of a restricted handler holds only idle
//! frames above its handler frame. So a `resume` that passes up only
//! `rups` pushes only idle frames.

use vstd::prelude::*;
use super::model::*;
use super::checker::*;

verus! {

// ---------------------------------------------------------------------------
// Definitions
// ---------------------------------------------------------------------------

/// The signature of the block of `f`.
pub open spec fn sig_of(prog: Prog, f: CFrame) -> Sig {
    prog.blocks[f.block].sig
}

/// The checker state of `f` at its pc.
pub open spec fn ss_of(prog: Prog, f: CFrame) -> SS {
    ss_at(prog, f.block, f.pc)
}

/// Frame `fr` can use capability `h`. A handler frame uses the capabilities
/// of its clauses.
pub open spec fn reaches(s: State, fr: Frame, h: HId) -> bool {
    match fr {
        Frame::Code(c) => c.env.contains(h),
        Frame::Handler(id) => s.hinfo[id].env.contains(h),
    }
}

/// A handler frame of `h` is at an index in `[a, b)` of `fr`.
pub open spec fn hid_in(fr: Seq<Frame>, a: int, b: int, h: HId) -> bool {
    exists|m: int| a <= m < b && 0 <= m < fr.len() && #[trigger] is_handler(fr[m], h)
}

/// The instruction that suspended `f` (the one before its pc).
pub open spec fn susp_instr(prog: Prog, f: CFrame) -> Instr {
    prog.blocks[f.block].code[f.pc - 1]
}

/// `i` is a suspension point.
pub open spec fn is_susp(i: Instr) -> bool {
    i is Call || i is Handle || i is Resume || i is Perform
}

/// `f` is suspended at a call, a handle, a resume or a perform.
pub open spec fn suspended(prog: Prog, f: CFrame) -> bool {
    code_ok(prog, f) && f.pc >= 1 && is_susp(susp_instr(prog, f))
}

/// Frame `i` of `fr`, if it is a code frame, is suspended.
pub open spec fn code_susp(prog: Prog, fr: Seq<Frame>, i: int) -> bool {
    fr[i] is Code ==> suspended(prog, fr[i]->Code_0)
}

/// The suspension point of `f` passes capability `h` up.
pub open spec fn up_has(prog: Prog, f: CFrame, h: HId) -> bool {
    match susp_instr(prog, f) {
        Instr::Call { caps, .. } => exists|j: int|
            0 <= j < caps.len() && f.env[#[trigger] caps[j] as int] == h,
        Instr::Handle { .. } => f.env.contains(h),
        Instr::Resume => match sig_of(prog, f).rups {
            None => f.env.contains(h),
            Some(r) => exists|j: int| 0 <= j < r.len() && f.env[#[trigger] r[j] as int] == h,
        },
        _ => false,
    }
}

/// Code frame `f` is at a pc that can only return (`quiet_at`).
pub open spec fn idle(prog: Prog, f: CFrame) -> bool {
    code_ok(prog, f) && quiet_at(prog.blocks[f.block].code, f.pc as int)
}

/// Frame `fr` uses no capability by itself: a handler frame, or an idle
/// code frame.
pub open spec fn idle_fr(prog: Prog, fr: Frame) -> bool {
    match fr {
        Frame::Code(c) => idle(prog, c),
        Frame::Handler(_) => true,
    }
}

/// The frames of `fr` from index `m` up use no capability.
pub open spec fn idle_from(prog: Prog, fr: Seq<Frame>, m: int) -> bool {
    forall|i: int| m <= i < fr.len() ==> #[trigger] idle_fr(prog, fr[i])
}

/// Frames `i < i2` of `fr`: a capability of frame `i2` is a handler between
/// them, or frame `i` passes it up.
pub open spec fn scope_at(prog: Prog, s: State, fr: Seq<Frame>, i: int, i2: int) -> bool {
    forall|h: HId|
        #[trigger] reaches(s, fr[i2], h) ==> hid_in(fr, i + 1, i2, h) || up_has(
            prog,
            fr[i]->Code_0,
            h,
        )
}

/// Every pair of frames of `fr` is scoped, if frame `i2` or a frame above
/// it is not idle.
pub open spec fn scoped(prog: Prog, s: State, fr: Seq<Frame>) -> bool {
    forall|i: int, i2: int|
        0 <= i < i2 < fr.len() && fr[i] is Code && !idle_from(prog, fr, i2) ==> #[trigger] scope_at(prog, s, fr, i, i2)
}

/// Every capability of a frame of `fr` has a handler frame below it, if
/// that frame or a frame above it is not idle.
pub open spec fn based(prog: Prog, s: State, fr: Seq<Frame>) -> bool {
    forall|m: int, h: HId|
        0 <= m < fr.len() && #[trigger] reaches(s, fr[m], h) && !idle_from(prog, fr, m) ==> hid_in(fr, 0, m, h)
}

/// For a continuation: every capability of a frame is a handler inside it,
/// or the clauses of its handler (frame 0) can use it, if that frame or a
/// frame above it is not idle.
pub open spec fn based_k(prog: Prog, s: State, fr: Seq<Frame>) -> bool {
    forall|m: int, h: HId|
        0 <= m < fr.len() && #[trigger] reaches(s, fr[m], h) && !idle_from(prog, fr, m) ==> hid_in(fr, 0, m, h)
            || reaches(s, fr[0], h)
}

/// A clause of handler instance `hi` has `rups`.
pub open spec fn restricted(prog: Prog, hi: HInfo) -> bool {
    exists|o: int| 0 <= o < hi.clauses.len() && (#[trigger] prog.blocks[hi.clauses[o]]).sig.rups is Some
}

/// The frame above handler frame `j`, if one exists and the handler is
/// restricted, is a frame of a body that is quiet after each perform.
pub open spec fn above_ok(prog: Prog, s: State, fr: Seq<Frame>, j: int) -> bool {
    j + 1 < fr.len() && restricted(prog, s.hinfo[fr[j]->Handler_0]) ==> {
        &&& fr[j + 1] is Code
        &&& quiet_body(prog, fr[j + 1]->Code_0.block)
    }
}

/// `above_ok` for every handler frame of `fr`.
pub open spec fn above_h(prog: Prog, s: State, fr: Seq<Frame>) -> bool {
    forall|j: int| 0 <= j < fr.len() && #[trigger] hframe(fr, j) ==> above_ok(prog, s, fr, j)
}

/// Frame `j` of `fr` is a handler frame.
pub open spec fn hframe(fr: Seq<Frame>, j: int) -> bool {
    fr[j] is Handler
}

/// The frame below handler frame `j` pushed it (at a handle or a resume), and
/// passes up only capabilities that the clauses of the handler can use.
pub open spec fn below_ok(prog: Prog, s: State, fr: Seq<Frame>, j: int) -> bool {
    &&& fr[j - 1] is Code
    &&& suspended(prog, fr[j - 1]->Code_0)
    &&& (susp_instr(prog, fr[j - 1]->Code_0) is Handle || susp_instr(prog, fr[j - 1]->Code_0) is Resume)
    &&& forall|h: HId| #[trigger] up_has(prog, fr[j - 1]->Code_0, h) ==> reaches(s, fr[j], h)
}

/// `below_ok` for every handler frame of `fr` above index 0.
pub open spec fn below_h(prog: Prog, s: State, fr: Seq<Frame>) -> bool {
    forall|j: int| 1 <= j < fr.len() && #[trigger] hframe(fr, j) ==> below_ok(prog, s, fr, j)
}

/// The handler ids in `env` have the effects `effs`.
pub open spec fn env_typed(s: State, env: Seq<HId>, effs: Seq<EffId>) -> bool {
    &&& env.len() == effs.len()
    &&& forall|m: int|
        0 <= m < env.len() ==> s.hinfo.contains_key(#[trigger] env[m]) && s.hinfo[env[m]].eff
            == effs[m]
}

/// `a` and `b` hold the same handler ids.
pub open spec fn same_set(a: Seq<HId>, b: Seq<HId>) -> bool {
    forall|h: HId| #![trigger a.contains(h)] #![trigger b.contains(h)] a.contains(h) <==> b.contains(h)
}

/// The continuation of clause frame `f`: it exists, its mode matches the
/// block, frame 0 is a handler frame, and `f` uses the capabilities of that
/// handler's clauses.
pub open spec fn k_link(prog: Prog, s: State, f: CFrame) -> bool {
    let kid = f.k->0;
    &&& s.konts.contains_key(kid)
    &&& s.konts[kid].multi == (sig_of(prog, f).kmode == Some(Mode::Multi))
    &&& s.konts[kid].frames.len() > 0
    &&& s.konts[kid].frames[0] is Handler
    &&& s.hinfo.contains_key(s.konts[kid].frames[0]->Handler_0)
    &&& same_set(f.env, s.hinfo[s.konts[kid].frames[0]->Handler_0].env)
    &&& sig_of(prog, f).rups is Some ==> restricted(prog, s.hinfo[s.konts[kid].frames[0]->Handler_0])
    &&& clause_of(s.hinfo[s.konts[kid].frames[0]->Handler_0], f.block)
}

/// Block `b` is a clause of handler instance `hi`.
pub open spec fn clause_of(hi: HInfo, b: BlockId) -> bool {
    exists|o: int| 0 <= o < hi.clauses.len() && #[trigger] hi.clauses[o] == b
}

/// The handler of each stop capability of frame `f` exists, and its
/// clauses are inert.
pub open spec fn kept_link(prog: Prog, s: State, f: CFrame) -> bool {
    forall|j: int| #[trigger] is_stop(sig_of(prog, f), j) ==> {
        &&& j < f.env.len()
        &&& s.hinfo.contains_key(f.env[j])
        &&& forall|o: int|
            0 <= o < s.hinfo[f.env[j]].clauses.len() ==> #[trigger] inert(prog, s.hinfo[f.env[j]].clauses[o])
    }
}

/// A well-formed code frame.
pub open spec fn cf_ok(prog: Prog, s: State, f: CFrame) -> bool {
    &&& code_ok(prog, f)
    &&& env_typed(s, f.env, ss_of(prog, f).env)
    &&& (f.k is Some <==> sig_of(prog, f).kmode is Some)
    &&& (f.k is Some ==> k_link(prog, s, f))
    &&& kept_link(prog, s, f)
}

/// A well-formed frame.
pub open spec fn frame_ok(prog: Prog, s: State, fr: Frame) -> bool {
    match fr {
        Frame::Code(c) => cf_ok(prog, s, c),
        Frame::Handler(id) => s.hinfo.contains_key(id),
    }
}

/// Every frame of `fr` is well formed.
pub open spec fn frames_ok(prog: Prog, s: State, fr: Seq<Frame>) -> bool {
    forall|i: int| 0 <= i < fr.len() ==> #[trigger] frame_ok(prog, s, fr[i])
}

/// The invariant of a stack `st`.
pub open spec fn stack_seq_ok(prog: Prog, s: State, st: Seq<Frame>) -> bool {
    &&& frames_ok(prog, s, st)
    &&& forall|i: int| 0 <= i < st.len() - 1 ==> #[trigger] code_susp(prog, st, i)
    &&& st.len() > 0 ==> st[0] is Code
    &&& scoped(prog, s, st)
    &&& based(prog, s, st)
    &&& below_h(prog, s, st)
    &&& above_h(prog, s, st)
}

/// The invariant of a continuation.
pub open spec fn kont_ok(prog: Prog, s: State, kt: Kont) -> bool {
    let fr = kt.frames;
    &&& fr.len() >= 2
    &&& fr[0] is Handler
    &&& frames_ok(prog, s, fr)
    &&& forall|i: int| 0 <= i < fr.len() ==> #[trigger] code_susp(prog, fr, i)
    &&& scoped(prog, s, fr)
    &&& based_k(prog, s, fr)
    &&& below_h(prog, s, fr)
    &&& above_h(prog, s, fr)
    &&& s.hinfo.contains_key(fr[0]->Handler_0) && restricted(prog, s.hinfo[fr[0]->Handler_0]) ==> idle_from(prog, fr, 1)
}

/// Clause `o` of a handler instance has the signature the checker asked for.
pub open spec fn clause_ok(prog: Prog, s: State, hi: HInfo, o: int) -> bool {
    let b = hi.clauses[o];
    &&& prog.blocks.contains_key(b)
    &&& env_typed(s, hi.env, prog.blocks[b].sig.caps)
    &&& prog.blocks[b].sig.rets.len() == 0
    &&& prog.blocks[b].sig.kmode == Some(prog.effs[hi.eff][o])
    &&& prog.blocks[b].sig.lins.len() == 0
    &&& prog.blocks[b].sig.stops.len() == 0
}

/// A well-formed handler instance.
pub open spec fn hinfo_ok(prog: Prog, s: State, hi: HInfo) -> bool {
    &&& prog.effs.contains_key(hi.eff)
    &&& hi.clauses.len() == prog.effs[hi.eff].len()
    &&& forall|o: int| 0 <= o < hi.clauses.len() ==> #[trigger] clause_ok(prog, s, hi, o)
}

/// The structural invariant.
pub open spec fn inv_a(prog: Prog, s: State) -> bool {
    &&& stack_seq_ok(prog, s, s.stack)
    &&& forall|k: KId| #[trigger] s.konts.contains_key(k) ==> k < s.next_k && kont_ok(prog, s, s.konts[k])
    &&& forall|h: HId| #[trigger] s.hinfo.contains_key(h) ==> h < s.next_h && hinfo_ok(prog, s, s.hinfo[h])
    &&& forall|r: ResId| #[trigger] s.res.contains_key(r) ==> r < s.next_res
}

/// `s2` keeps every handler instance and the frames and mode of every
/// continuation of `s`.
pub open spec fn agree(s: State, s2: State) -> bool {
    &&& forall|h: HId| #[trigger] s.hinfo.contains_key(h) ==> s2.hinfo.contains_key(h) && s2.hinfo[h] == s.hinfo[h]
    &&& forall|k: KId|
        #[trigger] s.konts.contains_key(k) ==> s2.konts.contains_key(k) && s2.konts[k].frames
            == s.konts[k].frames && s2.konts[k].multi == s.konts[k].multi
}

// ---------------------------------------------------------------------------
// Stability under `agree`
// ---------------------------------------------------------------------------

/// What a frame can use does not change under `agree`.
pub proof fn lemma_reaches_agree(s: State, s2: State, fr: Frame, h: HId)
    requires
        agree(s, s2),
        fr is Handler ==> s.hinfo.contains_key(fr->Handler_0),
    ensures
        reaches(s, fr, h) == reaches(s2, fr, h),
{
}

/// Environment typing survives `agree`.
pub proof fn lemma_env_typed_agree(s: State, s2: State, env: Seq<HId>, effs: Seq<EffId>)
    requires
        agree(s, s2),
        env_typed(s, env, effs),
    ensures
        env_typed(s2, env, effs),
{
    assert forall|m: int| 0 <= m < env.len() implies s2.hinfo.contains_key(#[trigger] env[m])
        && s2.hinfo[env[m]].eff == effs[m] by {
        assert(s.hinfo.contains_key(env[m]));
    }
}

/// A good code frame stays good under `agree`.
pub proof fn lemma_cf_ok_agree(prog: Prog, s: State, s2: State, f: CFrame)
    requires
        agree(s, s2),
        cf_ok(prog, s, f),
    ensures
        cf_ok(prog, s2, f),
{
    lemma_env_typed_agree(s, s2, f.env, ss_of(prog, f).env);
    if f.k is Some {
        let kid = f.k->0;
        assert(s.konts.contains_key(kid));
        let h0 = s.konts[kid].frames[0]->Handler_0;
        assert(s2.konts[kid].frames == s.konts[kid].frames);
        assert(s2.hinfo[h0] == s.hinfo[h0]);
    }
}

/// Good frames stay good under `agree`.
pub proof fn lemma_frames_agree(prog: Prog, s: State, s2: State, fr: Seq<Frame>)
    requires
        agree(s, s2),
        frames_ok(prog, s, fr),
    ensures
        frames_ok(prog, s2, fr),
        forall|i: int, h: HId|
            0 <= i < fr.len() ==> reaches(s, fr[i], h) == #[trigger] reaches(s2, fr[i], h),
{
    assert forall|i: int| 0 <= i < fr.len() implies #[trigger] frame_ok(prog, s2, fr[i]) by {
        assert(frame_ok(prog, s, fr[i]));
        match fr[i] {
            Frame::Code(c) => lemma_cf_ok_agree(prog, s, s2, c),
            Frame::Handler(_) => {},
        }
    }
    assert forall|i: int, h: HId| 0 <= i < fr.len() implies reaches(s, fr[i], h) == #[trigger] reaches(
        s2,
        fr[i],
        h,
    ) by {
        assert(frame_ok(prog, s, fr[i]));
    }
}

/// `scoped` survives `agree`.
pub proof fn lemma_scoped_agree(prog: Prog, s: State, s2: State, fr: Seq<Frame>)
    requires
        agree(s, s2),
        frames_ok(prog, s, fr),
        scoped(prog, s, fr),
    ensures
        scoped(prog, s2, fr),
{
    lemma_frames_agree(prog, s, s2, fr);
    assert forall|i: int, i2: int| 0 <= i < i2 < fr.len() && fr[i] is Code && !idle_from(prog, fr, i2) implies #[trigger] scope_at(
        prog,
        s2,
        fr,
        i,
        i2,
    ) by {
        assert(scope_at(prog, s, fr, i, i2));
        assert forall|h: HId| #[trigger] reaches(s2, fr[i2], h) implies hid_in(fr, i + 1, i2, h)
            || up_has(prog, fr[i]->Code_0, h) by {
            assert(reaches(s, fr[i2], h));
        }
    }
}

/// `based` survives `agree`.
pub proof fn lemma_based_agree(prog: Prog, s: State, s2: State, fr: Seq<Frame>)
    requires
        agree(s, s2),
        frames_ok(prog, s, fr),
        based(prog, s, fr),
    ensures
        based(prog, s2, fr),
{
    lemma_frames_agree(prog, s, s2, fr);
    assert forall|m: int, h: HId| 0 <= m < fr.len() && #[trigger] reaches(s2, fr[m], h) && !idle_from(prog, fr, m) implies hid_in(
        fr,
        0,
        m,
        h,
    ) by {
        assert(reaches(s, fr[m], h));
    }
}

/// `based_k` survives `agree`.
pub proof fn lemma_based_k_agree(prog: Prog, s: State, s2: State, fr: Seq<Frame>)
    requires
        agree(s, s2),
        frames_ok(prog, s, fr),
        fr.len() > 0,
        based_k(prog, s, fr),
    ensures
        based_k(prog, s2, fr),
{
    lemma_frames_agree(prog, s, s2, fr);
    assert forall|m: int, h: HId| 0 <= m < fr.len() && #[trigger] reaches(s2, fr[m], h) && !idle_from(prog, fr, m) implies hid_in(
        fr,
        0,
        m,
        h,
    ) || reaches(s2, fr[0], h) by {
        assert(reaches(s, fr[m], h));
        assert(reaches(s, fr[0], h) == reaches(s2, fr[0], h));
    }
}

/// `below_h` survives `agree`.
pub proof fn lemma_below_h_agree(prog: Prog, s: State, s2: State, fr: Seq<Frame>)
    requires
        agree(s, s2),
        frames_ok(prog, s, fr),
        below_h(prog, s, fr),
    ensures
        below_h(prog, s2, fr),
{
    lemma_frames_agree(prog, s, s2, fr);
    assert forall|j: int| 1 <= j < fr.len() && #[trigger] hframe(fr, j) implies below_ok(prog, s2, fr, j) by {
        assert(below_ok(prog, s, fr, j));
        assert forall|h: HId| #[trigger] up_has(prog, fr[j - 1]->Code_0, h) implies reaches(s2, fr[j], h) by {
            assert(reaches(s, fr[j], h));
        }
    }
}

/// `restricted` survives `agree` for a handler instance of `s`.
pub proof fn lemma_restricted_agree(prog: Prog, s: State, s2: State, h: HId)
    requires
        agree(s, s2),
        s.hinfo.contains_key(h),
    ensures
        restricted(prog, s2.hinfo[h]) == restricted(prog, s.hinfo[h]),
{
    assert(s2.hinfo[h] == s.hinfo[h]);
}

/// `above_h` survives `agree`.
pub proof fn lemma_above_h_agree(prog: Prog, s: State, s2: State, fr: Seq<Frame>)
    requires
        agree(s, s2),
        frames_ok(prog, s, fr),
        above_h(prog, s, fr),
    ensures
        above_h(prog, s2, fr),
{
    assert forall|j: int| 0 <= j < fr.len() && #[trigger] hframe(fr, j) implies above_ok(prog, s2, fr, j) by {
        assert(above_ok(prog, s, fr, j));
        assert(frame_ok(prog, s, fr[j]));
        lemma_restricted_agree(prog, s, s2, fr[j]->Handler_0);
    }
}

/// A good stack stays good under `agree`.
pub proof fn lemma_stack_seq_agree(prog: Prog, s: State, s2: State, st: Seq<Frame>)
    requires
        agree(s, s2),
        stack_seq_ok(prog, s, st),
    ensures
        stack_seq_ok(prog, s2, st),
{
    lemma_frames_agree(prog, s, s2, st);
    lemma_scoped_agree(prog, s, s2, st);
    lemma_based_agree(prog, s, s2, st);
    lemma_below_h_agree(prog, s, s2, st);
    lemma_above_h_agree(prog, s, s2, st);
}

/// A good continuation stays good under `agree`.
pub proof fn lemma_kont_agree(prog: Prog, s: State, s2: State, kt: Kont)
    requires
        agree(s, s2),
        kont_ok(prog, s, kt),
    ensures
        kont_ok(prog, s2, kt),
{
    lemma_frames_agree(prog, s, s2, kt.frames);
    lemma_scoped_agree(prog, s, s2, kt.frames);
    lemma_based_k_agree(prog, s, s2, kt.frames);
    lemma_below_h_agree(prog, s, s2, kt.frames);
    lemma_above_h_agree(prog, s, s2, kt.frames);
    assert(frame_ok(prog, s, kt.frames[0]));
    lemma_restricted_agree(prog, s, s2, kt.frames[0]->Handler_0);
}

/// A good handler instance stays good under `agree`.
pub proof fn lemma_hinfo_agree(prog: Prog, s: State, s2: State, hi: HInfo)
    requires
        agree(s, s2),
        hinfo_ok(prog, s, hi),
    ensures
        hinfo_ok(prog, s2, hi),
{
    assert forall|o: int| 0 <= o < hi.clauses.len() implies #[trigger] clause_ok(prog, s2, hi, o) by {
        assert(clause_ok(prog, s, hi, o));
        lemma_env_typed_agree(s, s2, hi.env, prog.blocks[hi.clauses[o]].sig.caps);
    }
}

/// The continuation and handler parts of `inv_a` carry over to `s2` when
/// `s2` agrees with `s` and has the same continuation ids and handlers.
pub proof fn lemma_rest_agree(prog: Prog, s: State, s2: State)
    requires
        inv_a(prog, s),
        agree(s, s2),
        s2.konts.dom() == s.konts.dom(),
        s2.hinfo == s.hinfo,
        s2.next_k == s.next_k,
        s2.next_h == s.next_h,
    ensures
        forall|k: KId| #[trigger] s2.konts.contains_key(k) ==> k < s2.next_k && kont_ok(prog, s2, s2.konts[k]),
        forall|h: HId| #[trigger] s2.hinfo.contains_key(h) ==> h < s2.next_h && hinfo_ok(prog, s2, s2.hinfo[h]),
{
    assert forall|k: KId| #[trigger] s2.konts.contains_key(k) implies k < s2.next_k && kont_ok(
        prog,
        s2,
        s2.konts[k],
    ) by {
        assert(s.konts.contains_key(k));
        lemma_kont_agree(prog, s, s2, s.konts[k]);
        assert(s2.konts[k].frames == s.konts[k].frames);
    }
    assert forall|h: HId| #[trigger] s2.hinfo.contains_key(h) implies h < s2.next_h && hinfo_ok(
        prog,
        s2,
        s2.hinfo[h],
    ) by {
        lemma_hinfo_agree(prog, s, s2, s.hinfo[h]);
    }
}

// ---------------------------------------------------------------------------
// Stack shapes
// ---------------------------------------------------------------------------

/// Handler frames move with their indices shifted by `d`.
pub proof fn lemma_hid_in_shift(fr: Seq<Frame>, fr2: Seq<Frame>, a: int, b: int, d: int, h: HId)
    requires
        hid_in(fr, a, b, h),
        forall|m: int| a <= m < b && 0 <= m < fr.len() ==> 0 <= m + d < fr2.len() && fr2[m + d] == fr[m],
    ensures
        hid_in(fr2, a + d, b + d, h),
{
    let m = choose|m: int| a <= m < b && 0 <= m < fr.len() && #[trigger] is_handler(fr[m], h);
    assert(is_handler(fr2[m + d], h));
}

/// A wider range holds every handler frame of a narrower one.
pub proof fn lemma_hid_in_widen(fr: Seq<Frame>, a: int, b: int, a2: int, b2: int, h: HId)
    requires
        hid_in(fr, a, b, h),
        a2 <= a,
        b <= b2,
    ensures
        hid_in(fr, a2, b2, h),
{
    let m = choose|m: int| a <= m < b && 0 <= m < fr.len() && #[trigger] is_handler(fr[m], h);
    assert(is_handler(fr[m], h));
}

/// A frame of `fr2` that is not idle is a frame of `fr` at the same index
/// (`fr2` agrees with `fr` from `a` to `b`, and holds nothing above `b`).
pub proof fn lemma_not_idle_from(prog: Prog, fr: Seq<Frame>, fr2: Seq<Frame>, i2: int, b: int)
    requires
        !idle_from(prog, fr2, i2),
        b <= fr.len(),
        forall|m: int| i2 <= m < fr2.len() && !#[trigger] idle_fr(prog, fr2[m]) ==> m < b && fr2[m] == fr[m],
    ensures
        !idle_from(prog, fr, i2),
{
    let m = choose|m: int| i2 <= m < fr2.len() && !#[trigger] idle_fr(prog, fr2[m]);
    assert(!idle_fr(prog, fr[m]));
}

/// A prefix of a good stack is a good stack.
pub proof fn lemma_stack_prefix(prog: Prog, s: State, st: Seq<Frame>, n: int)
    requires
        stack_seq_ok(prog, s, st),
        0 <= n <= st.len(),
    ensures
        stack_seq_ok(prog, s, st.subrange(0, n)),
{
    let st2 = st.subrange(0, n);
    assert forall|i: int| 0 <= i < st2.len() implies #[trigger] frame_ok(prog, s, st2[i]) by {
        assert(frame_ok(prog, s, st[i]));
    }
    assert forall|i: int| 0 <= i < st2.len() - 1 implies #[trigger] code_susp(prog, st2, i) by {
        assert(code_susp(prog, st, i));
    }
    assert forall|i: int, i2: int| 0 <= i < i2 < st2.len() && st2[i] is Code && !idle_from(prog, st2, i2) implies #[trigger] scope_at(
        prog,
        s,
        st2,
        i,
        i2,
    ) by {
        lemma_not_idle_from(prog, st, st2, i2, n);
        assert(scope_at(prog, s, st, i, i2));
        assert forall|h: HId| #[trigger] reaches(s, st2[i2], h) implies hid_in(st2, i + 1, i2, h)
            || up_has(prog, st2[i]->Code_0, h) by {
            assert(reaches(s, st[i2], h));
            if hid_in(st, i + 1, i2, h) {
                lemma_hid_in_shift(st, st2, i + 1, i2, 0, h);
            }
        }
    }
    assert forall|m: int, h: HId| 0 <= m < st2.len() && #[trigger] reaches(s, st2[m], h) && !idle_from(prog, st2, m) implies hid_in(
        st2,
        0,
        m,
        h,
    ) by {
        lemma_not_idle_from(prog, st, st2, m, n);
        assert(reaches(s, st[m], h));
        lemma_hid_in_shift(st, st2, 0, m, 0, h);
    }
    assert forall|j: int| 1 <= j < st2.len() && #[trigger] hframe(st2, j) implies below_ok(prog, s, st2, j) by {
        assert(hframe(st, j));
        assert(below_ok(prog, s, st, j));
        assert(st2[j - 1] == st[j - 1]);
    }
    assert forall|j: int| 0 <= j < st2.len() && #[trigger] hframe(st2, j) implies above_ok(prog, s, st2, j) by {
        assert(hframe(st, j));
        assert(above_ok(prog, s, st, j));
    }
}

/// The conditions on the frames `ext` that a suspension point of `f2` pushes.
pub open spec fn ext_ok(prog: Prog, s: State, f2: CFrame, ext: Seq<Frame>) -> bool {
    &&& frames_ok(prog, s, ext)
    &&& forall|i: int| 0 <= i < ext.len() - 1 ==> #[trigger] code_susp(prog, ext, i)
    &&& scoped(prog, s, ext)
    &&& below_h(prog, s, ext)
    &&& above_h(prog, s, ext)
    &&& forall|m: int, h: HId|
        0 <= m < ext.len() && #[trigger] reaches(s, ext[m], h) && !idle_from(prog, ext, m) ==> hid_in(ext, 0, m, h)
            || up_has(prog, f2, h)
    &&& ext.len() > 0 ==> suspended(prog, f2)
    &&& ext.len() > 0 && ext[0] is Handler ==> {
        &&& (susp_instr(prog, f2) is Handle || susp_instr(prog, f2) is Resume)
        &&& forall|h: HId| #[trigger] up_has(prog, f2, h) ==> reaches(s, ext[0], h)
    }
}

/// Replace the top frame `f` by `f2` (same capabilities), then push `ext`.
pub proof fn lemma_push_ext(prog: Prog, s: State, st: Seq<Frame>, f2: CFrame, ext: Seq<Frame>)
    requires
        stack_seq_ok(prog, s, st),
        st.len() > 0,
        st.last() is Code,
        cf_ok(prog, s, f2),
        same_set(f2.env, st.last()->Code_0.env),
        f2.block == st.last()->Code_0.block,
        !idle(prog, st.last()->Code_0) || (ext.len() == 0 && idle(prog, f2)),
        ext.len() > 0 ==> forall|h: HId| #[trigger] up_has(prog, f2, h) ==> st.last()->Code_0.env.contains(h),
        ext_ok(prog, s, f2, ext),
    ensures
        stack_seq_ok(prog, s, st.update(st.len() - 1, Frame::Code(f2)) + ext),
{
    let t = st.len() - 1;
    let f = st.last()->Code_0;
    let up = st.update(t, Frame::Code(f2));
    let st2 = up + ext;
    assert forall|m: int| 0 <= m < t implies st2[m] == st[m] by {}
    assert(st2[t] == Frame::Code(f2));
    assert forall|m: int| 0 <= m < ext.len() implies st2[t + 1 + m] == ext[m] by {}
    // frames
    assert forall|i: int| 0 <= i < st2.len() implies #[trigger] frame_ok(prog, s, st2[i]) by {
        if i < t {
            assert(frame_ok(prog, s, st[i]));
        } else if i > t {
            assert(frame_ok(prog, s, ext[i - t - 1]));
        }
    }
    assert forall|i: int| 0 <= i < st2.len() - 1 implies #[trigger] code_susp(prog, st2, i) by {
        if i < t {
            assert(code_susp(prog, st, i));
        } else if i > t {
            assert(code_susp(prog, ext, i - t - 1));
        }
    }
    // reach of the new top equals reach of the old top
    assert forall|h: HId| #[trigger] reaches(s, st2[t], h) implies reaches(s, st[t], h) by {}
    // a frame of `st2` at or below the top that is not idle has one in `st`
    assert forall|i2: int| 0 <= i2 <= t && !idle_from(prog, st2, i2) implies !idle_from(prog, st, i2) by {
        if !idle(prog, f) {
            assert(!idle_fr(prog, st[t]));
        } else {
            assert forall|m: int| i2 <= m < st2.len() && !#[trigger] idle_fr(prog, st2[m]) implies m < t && st2[m] == st[m] by {
                if m == t {
                    assert(idle_fr(prog, st2[t]));
                }
            }
            lemma_not_idle_from(prog, st, st2, i2, t);
        }
    }
    // the frames of `ext` are the top of `st2`
    assert forall|m: int| 0 <= m < ext.len() && !idle_from(prog, st2, t + 1 + m) implies !idle_from(prog, ext, m) by {
        let m2 = choose|m2: int| t + 1 + m <= m2 < st2.len() && !#[trigger] idle_fr(prog, st2[m2]);
        assert(!idle_fr(prog, ext[m2 - t - 1]));
    }
    assert(ext.len() > 0 ==> !idle_from(prog, st, t)) by {
        if ext.len() > 0 {
            assert(!idle_fr(prog, st[t]));
        }
    }
    // scoped
    assert forall|i: int, i2: int| 0 <= i < i2 < st2.len() && st2[i] is Code && !idle_from(prog, st2, i2) implies #[trigger] scope_at(
        prog,
        s,
        st2,
        i,
        i2,
    ) by {
        assert forall|h: HId| #[trigger] reaches(s, st2[i2], h) implies hid_in(st2, i + 1, i2, h)
            || up_has(prog, st2[i]->Code_0, h) by {
            if i2 < t {
                assert(!idle_from(prog, st, i2));
                assert(scope_at(prog, s, st, i, i2));
                assert(reaches(s, st[i2], h));
                if hid_in(st, i + 1, i2, h) {
                    lemma_hid_in_shift(st, st2, i + 1, i2, 0, h);
                }
            } else if i2 == t {
                assert(!idle_from(prog, st, t));
                assert(scope_at(prog, s, st, i, t));
                assert(reaches(s, st[t], h));
                if hid_in(st, i + 1, t, h) {
                    lemma_hid_in_shift(st, st2, i + 1, t, 0, h);
                }
            } else {
                let m = i2 - t - 1;
                assert(!idle_from(prog, ext, m));
                assert(reaches(s, ext[m], h));
                if i > t {
                    let mi = i - t - 1;
                    assert(scope_at(prog, s, ext, mi, m));
                    if hid_in(ext, mi + 1, m, h) {
                        lemma_hid_in_shift(ext, st2, mi + 1, m, t + 1, h);
                    }
                } else if hid_in(ext, 0, m, h) {
                    lemma_hid_in_shift(ext, st2, 0, m, t + 1, h);
                    lemma_hid_in_widen(st2, t + 1, i2, i + 1, i2, h);
                } else if i < t {
                    assert(up_has(prog, f2, h));
                    assert(reaches(s, st[t], h));
                    assert(scope_at(prog, s, st, i, t));
                    if hid_in(st, i + 1, t, h) {
                        lemma_hid_in_shift(st, st2, i + 1, t, 0, h);
                        lemma_hid_in_widen(st2, i + 1, t, i + 1, i2, h);
                    }
                }
            }
        }
    }
    // based
    assert forall|m: int, h: HId| 0 <= m < st2.len() && #[trigger] reaches(s, st2[m], h) && !idle_from(prog, st2, m) implies hid_in(
        st2,
        0,
        m,
        h,
    ) by {
        if m <= t {
            assert(!idle_from(prog, st, m));
            assert(reaches(s, st[m], h));
            lemma_hid_in_shift(st, st2, 0, m, 0, h);
        } else {
            let mm = m - t - 1;
            assert(!idle_from(prog, ext, mm));
            assert(reaches(s, ext[mm], h));
            if hid_in(ext, 0, mm, h) {
                lemma_hid_in_shift(ext, st2, 0, mm, t + 1, h);
                lemma_hid_in_widen(st2, t + 1, m, 0, m, h);
            } else {
                assert(up_has(prog, f2, h));
                assert(reaches(s, st[t], h));
                lemma_hid_in_shift(st, st2, 0, t, 0, h);
                lemma_hid_in_widen(st2, 0, t, 0, m, h);
            }
        }
    }
    // below_h
    assert forall|j: int| 1 <= j < st2.len() && #[trigger] hframe(st2, j) implies below_ok(prog, s, st2, j) by {
        if j < t {
            assert(hframe(st, j));
            assert(below_ok(prog, s, st, j));
        } else if j == t + 1 {
            assert(ext[0] is Handler);
        } else {
            let mj = j - t - 1;
            assert(mj >= 1);
            assert(hframe(ext, mj));
            assert(below_ok(prog, s, ext, mj));
            assert(st2[j - 1] == ext[mj - 1]);
        }
    }
    // above_h
    assert forall|j: int| 0 <= j < st2.len() && #[trigger] hframe(st2, j) implies above_ok(prog, s, st2, j) by {
        if j < t {
            assert(hframe(st, j));
            assert(above_ok(prog, s, st, j));
            if j + 1 == t {
                assert(st2[t] == Frame::Code(f2));
            } else {
                assert(st2[j + 1] == st[j + 1]);
            }
        } else if j > t {
            let mj = j - t - 1;
            assert(hframe(ext, mj));
            assert(above_ok(prog, s, ext, mj));
            if j + 1 < st2.len() {
                assert(st2[j + 1] == ext[mj + 1]);
            }
        }
    }
}

} // verus!

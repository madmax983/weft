//! # L-cert. The composition of the certificates
//!
//! Track P, item T12 of `docs/plan/trusted-base.md`. `weft check
//! --proof-coverage` gives the status "proved" to a body when the verified
//! functions `cert::borrowing_cert` and `cert::effects_cert` of
//! `crates/weft-verified/src/cert.rs` give it the verdict `Proved`. This
//! file joins their postconditions (`spec_borrowing_cert_ok`,
//! `spec_effects_cert_ok`) to the theorems of the glue, so that the claims
//! below follow from the verdicts alone:
//!
//! * `thm_cert_borrowing_body`: a body with the verdict `Proved` of the
//!   borrowing certificate has no W0301 error of the facts at a node of the
//!   body or at a node in no body, no fact trace of its mirror has UB, and
//!   the homes of the traces are the owner roots of the facts
//!   (`homes_link::thm_glue_w0301_owned`).
//! * `thm_cert_borrowing_rc`: no run of B1rc of that mirror has UB
//!   (`rc_link::thm_ir_rc_no_ub_checked`).
//! * `thm_cert_borrowing_all`: when each body of a component has the
//!   verdict `Proved`, the rows that the checker reports on have no W0301
//!   error of the spec (`copies_link::thm_copies_w0301_pruned`).
//! * `thm_cert_effects_body`: a body with the verdict `Proved` of the
//!   effects certificate has no effects error of the facts at a node of
//!   the body or at a node in no body, and each `Consume` of a run of its
//!   mirror finds a live value (`affine_link::thm_glue_tokens`).
//! * `thm_cert_effects_all`: when each body of a component has the verdict
//!   `Proved`, the facts of the flow analyses of the rows that the checker
//!   reports on have no effects error
//!   (`copies_link::thm_copies_effects_pruned`).

use vstd::prelude::*;
use crate::cert::*;
use crate::copies::{spec_rows_error, FactRows};
use crate::eff_embed::VProg;
use crate::eff_refine::{spec_eff_mapped, spec_covered as spec_eff_covered, EffRefinement};
use crate::flows_linear::{spec_abort_unhandled, spec_overwritten, spec_unconsumed};
use crate::flows_moves::spec_use_after_move;
use crate::flows_multi::spec_live_across_multi;
use crate::ir_embed::{spec_bound_ok, EmbedBody};
use crate::ir_refine::{spec_covered, spec_f_error, spec_mapped, Refinement};
use crate::held_link::{slot_start, Cells};
use crate::stores_link::is_fact_trace;
use crate::homes_link::{owned_home, thm_glue_w0301_owned};
use crate::ir_held::{spec_home_is, spec_owned};
use crate::rc_link::{rc_rr, rc_hg, embed_rb, thm_ir_rc_no_ub_checked};
use crate::rc::{RState, rc_inv, is_rc_trace};
use crate::model::{DState, SState, ub};
use crate::multi::sel;
use crate::soundness::inv;
use crate::embed_link::{embed, embed_ms0};
use crate::effects::model::{State, is_trace, init, at_instr, instr_at, tf, slot_live};
use crate::eff_link::embed_eff;

verus! {

// ---------------------------------------------------------------------------
// The borrowing certificate
// ---------------------------------------------------------------------------

/// **A body proved by the borrowing certificate.** If `borrowing_cert`
/// gives `c` and the verdict `Proved` to body `k`, then the W0301 facts of
/// the component have no W0301 error at a node of the body or at a node in
/// no body, no fact trace of the mirror of the body with its homes, its
/// map and its stores of the IR has UB, and the homes are the owner roots
/// of the facts: the mirror variable of each pair has the home `x` exactly
/// when the facts own its variable of the facts at `x` (`owned_home`).
pub proof fn thm_cert_borrowing_body(
    rc: FactRows,
    gc: Seq<(usize, usize)>,
    rp: FactRows,
    gp: Seq<(usize, usize)>,
    bodies: Seq<BorrowBody>,
    maps: Seq<Refinement>,
    c: BorrowCert,
    k: int,
    ss0: SState,
    path: Seq<nat>,
    trace: Seq<DState>,
    cells: Seq<Cells>,
)
    requires
        spec_borrowing_cert_ok(rc, gc, rp, gp, bodies, maps, c),
        0 <= k < bodies.len(),
        c.verdicts@[k] is Proved,
        inv(trace[0], ss0),
        sel(ss0, embed_ms0(bodies[k].mirror->0)),
        is_fact_trace(bodies[k].mirror->0, c.homes@[k]@, rc, maps[k], bodies[k].stores@, path, trace, cells),
        slot_start(bodies[k].mirror->0, c.homes@[k]@, trace[0], cells[0]),
    ensures
        bodies[k].mirror is Some,
        forall|v: usize, n: int| spec_mapped(maps[k], n) || !spec_covered(c.cover@, n) ==> !#[trigger] spec_f_error(c.fc, v, n),
        forall|j: int| 0 <= j < trace.len() ==> !#[trigger] ub(trace[j], embed(bodies[k].mirror->0)[path[j] as int].instr),
        forall|i: int, x: usize|
            #![trigger spec_home_is(c.homes@[k]@, bodies[k].pairs@[i].0, x)]
            #![trigger spec_owned(rc, bodies[k].vars@[i], x)]
            0 <= i < bodies[k].pairs@.len() ==> (spec_home_is(c.homes@[k]@, bodies[k].pairs@[i].0, x)
                <==> spec_owned(rc, bodies[k].vars@[i], x)),
        forall|w: usize, x: usize| #[trigger] spec_home_is(c.homes@[k]@, w, x) ==> owned_home(
            bodies[k].mirror->0,
            rc,
            bodies[k].vars@,
            bodies[k].pairs@,
            w,
            x,
        ),
{
    let b = bodies[k].mirror->0;
    assert(spec_borrow_body(
        c.fc,
        c.cover@,
        rc,
        b,
        maps[k],
        bodies[k].rc,
        bodies[k].vars@,
        bodies[k].pairs@,
        c.homes@[k]@,
        bodies[k].stores@,
    ));
    let unb = choose|unb: spec_fn(int, int) -> bool| spec_bound_ok(b, unb);
    thm_glue_w0301_owned(
        c.fc,
        b,
        maps[k],
        c.cover@,
        unb,
        bodies[k].vars@,
        bodies[k].pairs@,
        c.homes@[k]@,
        rc,
        bodies[k].stores@,
        ss0,
        path,
        trace,
        cells,
    );
}

/// **The runs of B1rc of a proved body.** If `borrowing_cert` gives the
/// verdict `Proved` to body `k`, no run of B1rc of its mirror with its
/// `rc` table has UB.
pub proof fn thm_cert_borrowing_rc(
    rc: FactRows,
    gc: Seq<(usize, usize)>,
    rp: FactRows,
    gp: Seq<(usize, usize)>,
    bodies: Seq<BorrowBody>,
    maps: Seq<Refinement>,
    c: BorrowCert,
    k: int,
    ss0: SState,
    path: Seq<nat>,
    trace: Seq<RState>,
)
    requires
        spec_borrowing_cert_ok(rc, gc, rp, gp, bodies, maps, c),
        0 <= k < bodies.len(),
        c.verdicts@[k] is Proved,
        rc_inv(
            (bodies[k].mirror->0).nl as nat,
            rc_rr(bodies[k].mirror->0, bodies[k].rc),
            rc_hg(bodies[k].mirror->0, bodies[k].rc),
            trace[0],
            ss0,
            embed_ms0(bodies[k].mirror->0),
        ),
        is_rc_trace(
            (bodies[k].mirror->0).nl as nat,
            rc_rr(bodies[k].mirror->0, bodies[k].rc),
            rc_hg(bodies[k].mirror->0, bodies[k].rc),
            embed(bodies[k].mirror->0),
            embed_rb(bodies[k].mirror->0, bodies[k].rc),
            path,
            trace,
        ),
    ensures
        forall|j: int| 0 <= j < trace.len() ==> !#[trigger] ub(trace[j].v, embed(bodies[k].mirror->0)[path[j] as int].instr),
{
    let b = bodies[k].mirror->0;
    let unb = choose|unb: spec_fn(int, int) -> bool| spec_bound_ok(b, unb);
    thm_ir_rc_no_ub_checked(b, bodies[k].rc, rc, maps[k], unb, ss0, path, trace);
}

/// The mirror of each body, for a component whose bodies are all proved.
pub open spec fn cert_mirrors(bodies: Seq<BorrowBody>) -> Seq<EmbedBody> {
    Seq::new(bodies.len(), |k: int| bodies[k].mirror->0)
}

/// **A component proved by the borrowing certificate.** If
/// `borrowing_cert` gives `c` and the verdict `Proved` to each body, the
/// rows `rp` that the checker reports on have no W0301 error of the spec.
pub proof fn thm_cert_borrowing_all(
    rc: FactRows,
    gc: Seq<(usize, usize)>,
    rp: FactRows,
    gp: Seq<(usize, usize)>,
    bodies: Seq<BorrowBody>,
    maps: Seq<Refinement>,
    c: BorrowCert,
)
    requires
        spec_borrowing_cert_ok(rc, gc, rp, gp, bodies, maps, c),
        forall|k: int| 0 <= k < bodies.len() ==> #[trigger] c.verdicts@[k] is Proved,
    ensures
        forall|v: usize, n: int| !#[trigger] spec_rows_error(rp, c.wp, v, n),
{
    let bs = cert_mirrors(bodies);
    assert forall|k: int| 0 <= k < maps.len() implies #[trigger] crate::ir_refine::spec_refines(c.fc, bs[k], maps[k]) by {
        assert(c.verdicts@[k] is Proved);
    }
    assert forall|k: int| 0 <= k < bs.len() implies #[trigger] crate::ir_embed::spec_accepts(bs[k]) by {
        assert(c.verdicts@[k] is Proved);
    }
    assert(c.verdicts@[0] is Proved);
    crate::copies_link::thm_copies_w0301_pruned(c.wc, c.fc, rp, gp, c.wp, c.fp, bs, maps, c.cover@);
}

// ---------------------------------------------------------------------------
// The effects certificate
// ---------------------------------------------------------------------------

/// **A body proved by the effects certificate.** If `effects_cert` gives
/// `c` and the verdict `Proved` to body `k`, then the facts of the flow
/// analyses of the component have no effects error at a node of the body
/// or at a node in no body, and in each run of the embedding of the mirror
/// of the body, each `Consume` finds a live value in its slot.
pub proof fn thm_cert_effects_body(
    rc: FactRows,
    rp: FactRows,
    bodies: Seq<EffBody>,
    maps: Seq<EffRefinement>,
    c: EffCert,
    k: int,
    tr: Seq<State>,
)
    requires
        spec_effects_cert_ok(rc, rp, bodies, maps, c),
        0 <= k < bodies.len(),
        c.verdicts@[k] is Proved,
        is_trace(embed_eff(bodies[k].prog->0@), tr),
        tr[0] == init(embed_eff(bodies[k].prog->0@)),
    ensures
        bodies[k].prog is Some && bodies[k].map is Some,
        forall|v: int, n: int|
            spec_eff_mapped(maps[bodies[k].map->0 as int], n) || !spec_eff_covered(c.cover@, n) ==> !#[trigger] spec_unconsumed(&c.fc, v, n),
        forall|v: int, n: int|
            spec_eff_mapped(maps[bodies[k].map->0 as int], n) || !spec_eff_covered(c.cover@, n) ==> !#[trigger] spec_overwritten(&c.fc, v, n),
        forall|v: int, n: int|
            spec_eff_mapped(maps[bodies[k].map->0 as int], n) || !spec_eff_covered(c.cover@, n) ==> !#[trigger] spec_abort_unhandled(&c.fc, v, n),
        forall|v: int, n: int|
            spec_eff_mapped(maps[bodies[k].map->0 as int], n) || !spec_eff_covered(c.cover@, n) ==> !#[trigger] spec_use_after_move(&c.fc, v, n),
        forall|v: int, n: int|
            spec_eff_mapped(maps[bodies[k].map->0 as int], n) || !spec_eff_covered(c.cover@, n) ==> !#[trigger] spec_live_across_multi(&c.fc, v, n),
        forall|i: int|
            0 <= i < tr.len() && at_instr(embed_eff(bodies[k].prog->0@), #[trigger] tr[i]) && instr_at(embed_eff(bodies[k].prog->0@), tf(tr[i])) is Consume
                ==> slot_live(tr[i], tf(tr[i]), instr_at(embed_eff(bodies[k].prog->0@), tf(tr[i]))->Consume_slot),
{
    let p = bodies[k].prog->0@;
    let r = maps[bodies[k].map->0 as int];
    assert(spec_eff_body(&c.fc, c.cover@, p, r));
    crate::affine_link::thm_glue_tokens(&c.fc, p, r, c.cover@, tr);
}

/// The program of each body, for a component whose bodies are all proved.
pub open spec fn cert_progs(bodies: Seq<EffBody>) -> Seq<VProg> {
    Seq::new(bodies.len(), |k: int| bodies[k].prog->0@)
}

/// **A component proved by the effects certificate.** If `effects_cert`
/// gives `c` and the verdict `Proved` to each body, the facts of the flow
/// analyses of the rows `rp` that the checker reports on have no
/// `unconsumed`, `overwritten`, `abort_unhandled`, `use_after_move` or
/// `live_across_multi`.
pub proof fn thm_cert_effects_all(
    rc: FactRows,
    rp: FactRows,
    bodies: Seq<EffBody>,
    maps: Seq<EffRefinement>,
    c: EffCert,
)
    requires
        spec_effects_cert_ok(rc, rp, bodies, maps, c),
        forall|k: int| 0 <= k < bodies.len() ==> #[trigger] c.verdicts@[k] is Proved,
    ensures
        forall|v: int, n: int| !#[trigger] spec_unconsumed(&c.fp, v, n),
        forall|v: int, n: int| !#[trigger] spec_overwritten(&c.fp, v, n),
        forall|v: int, n: int| !#[trigger] spec_abort_unhandled(&c.fp, v, n),
        forall|v: int, n: int| !#[trigger] spec_use_after_move(&c.fp, v, n),
        forall|v: int, n: int| !#[trigger] spec_live_across_multi(&c.fp, v, n),
{
    let ps = cert_progs(bodies);
    assert forall|k: int| 0 <= k < maps.len() implies #[trigger] crate::eff_refine::spec_eff_refines(&c.fc, ps[k], maps[k])
        && crate::eff_embed::spec_eff_ok(ps[k]) by {
        assert(c.verdicts@[k] is Proved);
        assert(bodies[k].map->0 == k);
    }
    assert forall|k: int| 0 <= k < maps.len() implies #[trigger] crate::eff_refine::spec_eff_moves_rest(&c.fc, maps[k]) by {
        assert(c.verdicts@[k] is Proved);
        assert(bodies[k].map->0 == k);
    }
    assert(c.verdicts@[0] is Proved);
    crate::copies_link::thm_copies_effects_pruned(rp, &c.fc, &c.fp, ps, maps, c.cover@);
}

} // verus!

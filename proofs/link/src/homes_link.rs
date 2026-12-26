//! # L2-homes. The homes are the owner roots of the facts
//!
//! Track P, trusted-base item T5 (`docs/plan/trusted-base.md`). The traces
//! of `held_link.rs` and `stores_link.rs` store the value of a binding into
//! the cell of the home of its variable. The homes come from the pairs of
//! the glue (`weft_sema::factgen::embed::homes_of`): one pair for each
//! variable of the facts with a mirror variable. Before, the glue read the
//! roots of the locals (`Roots::local_roots`), and the roots of the stores
//! of the IR (`factgen::stores::target`) read the same table. So a wrong
//! root of a local moved the homes and the stores in the same way, and
//! `ir_stores::stores_ok` did not see it.
//!
//! Now the glue reads the owner rows of the facts (`owner(Rt, V)`), and the
//! verified check `ir_held::homes_owned` (`spec_homes_owned`) checks each
//! pair: its home is `Some(x)` exactly when the facts own its variable at
//! the root `x` (`spec_owned`). The verified `ir_held::mirror_homes` makes
//! the homes from all the pairs: a pair with no home is a claim too (the
//! facts do not own its variable, so its mirror variable has no home).
//! Each version of a local has the owner row of the local (the fact
//! generator adds the owner rows before `Holders::finish`), so the
//! versions of one mirror variable agree.
//!
//! * `thm_homes_owned`: with these checks, the mirror variable of each
//!   pair has the home `x` exactly when the facts own the variable of the
//!   facts of the pair at `x`. So a mirror variable of a variable of the
//!   facts with no owner row has no home. A mirror variable with the home
//!   `x` has a variable of the facts that the facts own at `x`, or it is a
//!   new parameter of the glue with the root `x` of the sources of its
//!   loads (`owned_home`). So the premise "the homes are the homes of the
//!   variables of the facts" is no premise now: the checks decide it from
//!   the owner rows.
//! * `thm_glue_w0301_owned`: `thm_glue_w0301_via` with these checks.
//! * `ex_homes_owned_not_vacuous`: a vacuity guard. Variable 0 of the facts
//!   is owned at the root 0 and variable 1 has no owner. With mirror
//!   variables 0 and 1, the pairs `(0, Some(0))` and `(1, None)` pass the
//!   checks: mirror variable 0 gets the home 0, and mirror variable 1 gets
//!   no home. With one mirror variable for both, the pairs `(0, Some(0))`
//!   and `(0, None)` pass `homes_owned`, but `mirror_homes` refuses them.
//!   Another root, no home for variable 0, or a home for variable 1 fails
//!   `homes_owned`.
//!
//! What stays glue: the owner rows against the IR (T1). They are facts of
//! the checker (`frees_at` reads them), so a wrong owner row is a wrong
//! fact. The fact generator makes the owner row of each local from
//! `Roots::local_roots`, so a wrong root there still moves the owner rows
//! and the roots of the stores in the same way (T5 is narrowed to T1, not
//! closed). The mirror variable of each variable of the facts (T6).
//! `cert_link::thm_cert_borrowing_body` uses `thm_glue_w0301_owned`.

use vstd::prelude::*;
use crate::ir_embed::{EmbedBody, EmbedInstr, EmbedNode, spec_embed_ok, spec_bound_ok, spec_accepts};
use crate::ir_held::{
    spec_held_ok, spec_home_is, spec_homes_of, spec_named, spec_fresh_root, spec_owned, spec_owner_row,
    spec_home_owned, spec_homes_owned, spec_pairs_agree, homes_owned, mirror_homes,
};
use crate::ir_stores::{IrStore, spec_stores_ok, spec_via_ok};
use crate::copies::{FactRows, RowPlace};
use crate::ir_refine::{FactGraph, Refinement, spec_refines, spec_ir_rest, spec_covered, spec_mapped, spec_f_error};
use crate::model::{DState, SState, ub};
use crate::multi::sel;
use crate::soundness::inv;
use crate::embed_link::{embed, embed_ms0};
use crate::held_link::{Cells, slot_start, ex_node, ex_groups};
use crate::stores_link::{is_fact_trace, thm_glue_w0301_via};

verus! {
/// Mirror variable `w` has the home `x` as the facts say: a variable of the
/// facts of `w` (a pair of `w`) is owned at the root `x` (`spec_owned`), or
/// `w` is a new parameter of the glue that no pair names, with the root `x`
/// of the sources of its loads (`spec_fresh_root`).
pub open spec fn owned_home(
    b: EmbedBody,
    rows: FactRows,
    vars: Seq<usize>,
    pairs: Seq<(usize, Option<usize>)>,
    w: usize,
    x: usize,
) -> bool {
    ||| exists|i: int| 0 <= i < pairs.len() && pairs[i].0 == w && #[trigger] spec_owned(rows, vars[i], x)
    ||| !spec_named(pairs, w) && spec_fresh_root(b, w, x)
}

/// **The homes are the owner roots of the facts.** If the verified check
/// `ir_held::homes_owned` accepts the pairs of the glue
/// (`spec_homes_owned`) and the homes come from all the pairs
/// (`ir_held::mirror_homes`, `spec_homes_of`), then:
///
/// - the mirror variable of each pair has the home `x` exactly when the
///   facts own the variable of the facts of the pair at the root `x`. So a
///   mirror variable of a variable of the facts with no owner row has no
///   home;
/// - a mirror variable with the home `x` has a variable of the facts that
///   the facts own at `x`, or it is a new parameter of the glue with the
///   root `x` (`owned_home`).
///
/// So the homes of the traces of `held_link` and of this file are the
/// owner roots of the facts (`owner(Rt, V)`), not the roots of the locals
/// of the glue (`Roots::local_roots`), which the roots of the stores read.
pub proof fn thm_homes_owned(
    b: EmbedBody,
    rows: FactRows,
    vars: Seq<usize>,
    pairs: Seq<(usize, Option<usize>)>,
    homes: Seq<Option<usize>>,
)
    requires
        spec_homes_owned(rows, vars, pairs),
        spec_homes_of(b, pairs, homes),
    ensures
        forall|i: int, x: usize|
            #![trigger spec_home_is(homes, pairs[i].0, x)]
            #![trigger spec_owned(rows, vars[i], x)]
            0 <= i < pairs.len() ==> (spec_home_is(homes, pairs[i].0, x) <==> spec_owned(rows, vars[i], x)),
        forall|w: usize, x: usize| #[trigger] spec_home_is(homes, w, x) ==> owned_home(b, rows, vars, pairs, w, x),
{
    assert forall|i: int, x: usize|
        #![trigger spec_home_is(homes, pairs[i].0, x)]
        #![trigger spec_owned(rows, vars[i], x)]
        0 <= i < pairs.len() implies (spec_home_is(homes, pairs[i].0, x) <==> spec_owned(rows, vars[i], x)) by {
        assert(spec_home_owned(rows, vars[i], pairs[i].1));
        assert(pairs[i].0 < homes.len() && homes[pairs[i].0 as int] == pairs[i].1);
    }
    assert forall|w: usize, x: usize| #[trigger] spec_home_is(homes, w, x) implies owned_home(
        b,
        rows,
        vars,
        pairs,
        w,
        x,
    ) by {
        if spec_named(pairs, w) {
            let i = choose|i: int| 0 <= i < pairs.len() && #[trigger] pairs[i].0 == w;
            assert(homes[pairs[i].0 as int] == pairs[i].1);
            assert(pairs[i].1 == Some(x));
            assert(spec_home_owned(rows, vars[i], pairs[i].1));
            assert(spec_owned(rows, vars[i], x));
        } else {
            assert(spec_fresh_root(b, w, x));
        }
    }
}

/// **The W0301 certificate with the homes of the facts.**
/// `thm_glue_w0301_via` with the homes of the owner rows: if the verified
/// check `ir_held::homes_owned` accepts the pairs of the glue and the homes
/// come from all the pairs (`ir_held::mirror_homes`), then, with the checks of `thm_glue_w0301_via`,
/// the facts of the checker have no W0301 error at a node of the body or
/// at a node in no body, no fact trace of the mirror has UB, and the homes
/// of the traces are the owner roots of the facts (`thm_homes_owned`).
pub proof fn thm_glue_w0301_owned(
    f: FactGraph,
    b: EmbedBody,
    r: Refinement,
    cover: Seq<bool>,
    unb: spec_fn(int, int) -> bool,
    vars: Seq<usize>,
    pairs: Seq<(usize, Option<usize>)>,
    homes: Seq<Option<usize>>,
    rows: FactRows,
    st: Seq<IrStore>,
    ss0: SState,
    path: Seq<nat>,
    trace: Seq<DState>,
    cells: Seq<Cells>,
)
    requires
        spec_refines(f, b, r),
        spec_ir_rest(f, cover),
        spec_embed_ok(b),
        spec_bound_ok(b, unb),
        spec_accepts(b),
        spec_homes_owned(rows, vars, pairs),
        spec_homes_of(b, pairs, homes),
        spec_held_ok(b, homes),
        spec_stores_ok(b, homes, st),
        spec_via_ok(b, rows, r, st),
        inv(trace[0], ss0),
        sel(ss0, embed_ms0(b)),
        is_fact_trace(b, homes, rows, r, st, path, trace, cells),
        slot_start(b, homes, trace[0], cells[0]),
    ensures
        forall|v: usize, n: int| spec_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_f_error(f, v, n),
        forall|k: int| 0 <= k < trace.len() ==> !#[trigger] ub(trace[k], embed(b)[path[k] as int].instr),
        forall|i: int, x: usize|
            #![trigger spec_home_is(homes, pairs[i].0, x)]
            #![trigger spec_owned(rows, vars[i], x)]
            0 <= i < pairs.len() ==> (spec_home_is(homes, pairs[i].0, x) <==> spec_owned(rows, vars[i], x)),
        forall|w: usize, x: usize| #[trigger] spec_home_is(homes, w, x) ==> owned_home(b, rows, vars, pairs, w, x),
{
    thm_homes_owned(b, rows, vars, pairs, homes);
    thm_glue_w0301_via(f, b, r, cover, unb, pairs, homes, rows, st, ss0, path, trace, cells);
}

/// The rows of the guard `ex_homes_owned_not_vacuous`: one place, of the
/// root `0` (of two roots), and the fact `owner(0, 0)`: the facts own
/// variable 0 at the root 0.
fn ex_owner_rows() -> (r: FactRows)
    ensures
        r.places@.len() == 1,
        r.places@[0].root == 0,
        r.owner@ == seq![(0usize, 0usize)],
{
    let mut places: Vec<RowPlace> = Vec::new();
    places.push(RowPlace { root: 0, parent: None, steps: Vec::new(), wildcard: false, one_place: false });
    let mut owner: Vec<(usize, usize)> = Vec::new();
    owner.push((0, 0));
    let r = FactRows {
        nodes: 1,
        vars: 2,
        roots: 2,
        tasks: 0,
        caps: 0,
        places,
        linear: Vec::new(),
        has_on_abort: Vec::new(),
        once: Vec::new(),
        immovable: Vec::new(),
        cfg_edge: Vec::new(),
        points_into: Vec::new(),
        mutates_at: Vec::new(),
        performs_at: Vec::new(),
        performs_once_at: Vec::new(),
        footprint: Vec::new(),
        rebound_at: Vec::new(),
        uses: Vec::new(),
        moved_at: Vec::new(),
        scope_end: Vec::new(),
        overwrites: Vec::new(),
        unset_at: Vec::new(),
        empty_at: Vec::new(),
        unwound_at: Vec::new(),
        owner,
        moved_part: Vec::new(),
        rest_linear: Vec::new(),
        renews_at: Vec::new(),
        releases_at: Vec::new(),
        spared_at: Vec::new(),
        resumes_at: Vec::new(),
        spawned_at: Vec::new(),
        captures: Vec::new(),
        lends_mut: Vec::new(),
        writes_via: Vec::new(),
        call_arg: Vec::new(),
        may_abort: Vec::new(),
        multi_at: Vec::new(),
        clause_multi: Vec::new(),
        body_multi: Vec::new(),
    };
    proof {
        assert(r.owner@ =~= seq![(0usize, 0usize)]);
    }
    r
}

/// Two pairs: variable 0 of the facts with mirror variable 0 and the home
/// `h0`, and variable 1 of the facts with mirror variable `w1` and the home
/// `h1`.
fn ex_owner_pairs(w1: usize, h0: Option<usize>, h1: Option<usize>) -> (r: (Vec<usize>, Vec<(usize, Option<usize>)>))
    ensures
        r.0@ == seq![0usize, 1usize],
        r.1@ == seq![(0usize, h0), (w1, h1)],
{
    let mut vars: Vec<usize> = Vec::new();
    vars.push(0);
    vars.push(1);
    let mut pairs: Vec<(usize, Option<usize>)> = Vec::new();
    pairs.push((0, h0));
    pairs.push((w1, h1));
    proof {
        assert(vars@ =~= seq![0usize, 1usize]);
        assert(pairs@ =~= seq![(0usize, h0), (w1, h1)]);
    }
    (vars, pairs)
}

/// Vacuity guard. The facts own variable 0 at the root 0 and do not own
/// variable 1. With mirror variables 0 and 1, the pairs `(0, Some(0))` and
/// `(1, None)` pass the checks: mirror variable 0 gets the home 0 and
/// mirror variable 1 gets no home (`thm_homes_owned`). With one mirror
/// variable for both (a version with an owner row and a version with no
/// owner row), the pairs `(0, Some(0))` and `(0, None)` pass
/// `homes_owned`, but `mirror_homes` refuses them: the pair with no home is
/// a claim too. `homes_owned` fails with another root for variable 0, with
/// no home for variable 0, and with a home for variable 1.
pub fn ex_homes_owned_not_vacuous() {
    let rows = ex_owner_rows();
    proof {
        assert(spec_owner_row(rows, 0, 0, 0));
        assert(spec_owned(rows, 0, 0));
        assert forall|x: usize| #[trigger] spec_owned(rows, 0, x) implies Some(0usize) == Some(x) by {
            let i = choose|i: int| 0 <= i < rows.owner@.len() && #[trigger] spec_owner_row(rows, i, 0, x);
            assert(i == 0);
        }
        assert(spec_home_owned(rows, 0, Some(0)));
        assert forall|x: usize| !#[trigger] spec_owned(rows, 1, x) by {
            if spec_owned(rows, 1, x) {
                let i = choose|i: int| 0 <= i < rows.owner@.len() && #[trigger] spec_owner_row(rows, i, 1, x);
                assert(i == 0);
            }
        }
        assert(spec_home_owned(rows, 1, None));
    }
    let (vars, pairs) = ex_owner_pairs(1, Some(0), None);
    let ok = homes_owned(&rows, vars.as_slice(), pairs.as_slice());
    proof {
        assert(spec_homes_owned(rows, vars@, pairs@));
        assert(ok);
    }
    let mut nodes: Vec<EmbedNode> = Vec::new();
    nodes.push(ex_node(EmbedInstr::Nop, None));
    let b = EmbedBody { nodes, groups: ex_groups(2), params: Vec::new(), nl: 0, live: Vec::new(), clos: Vec::new(), wide: Vec::new() };
    let homes = mirror_homes(&b, pairs.as_slice());
    proof {
        let p = pairs@;
        assert(spec_pairs_agree(b, p));
        assert(homes is Some);
        let h = homes->0@;
        thm_homes_owned(b, rows, vars@, p, h);
        assert(spec_owned(rows, vars@[0], 0));
        assert(spec_home_is(h, p[0].0, 0));
        assert(spec_home_is(h, 0, 0));
        assert(h[1] is None) by {
            if h[1] is Some {
                assert(spec_home_is(h, p[1].0, h[1]->0));
                assert(spec_owned(rows, vars@[1], h[1]->0));
            }
        }
    }
    // One mirror variable for an owned and a not owned variable of the facts.
    let (vars0, mixed) = ex_owner_pairs(0, Some(0), None);
    let ok_mixed = homes_owned(&rows, vars0.as_slice(), mixed.as_slice());
    let no_homes = mirror_homes(&b, mixed.as_slice());
    proof {
        assert(spec_homes_owned(rows, vars0@, mixed@));
        assert(ok_mixed);
        let p = mixed@;
        assert(p[0].0 == p[1].0 && p[0].1 != p[1].1);
        assert(!spec_pairs_agree(b, p));
        assert(no_homes is None);
    }
    // Another root for variable 0.
    let (vars1, wrong) = ex_owner_pairs(0, Some(1), None);
    let bad = homes_owned(&rows, vars1.as_slice(), wrong.as_slice());
    proof {
        assert(spec_owner_row(rows, 0, 0, 0));
        assert(spec_owned(rows, 0, 0));
        assert(!spec_home_owned(rows, vars1@[0], wrong@[0].1));
        assert(!bad);
    }
    // No home for variable 0, which the facts own.
    let (vars2, lost) = ex_owner_pairs(0, None, None);
    let bad_lost = homes_owned(&rows, vars2.as_slice(), lost.as_slice());
    proof {
        assert(spec_owner_row(rows, 0, 0, 0));
        assert(spec_owned(rows, 0, 0));
        assert(!spec_home_owned(rows, vars2@[0], lost@[0].1));
        assert(!bad_lost);
    }
    // A home for variable 1, which the facts do not own.
    let (vars3, more) = ex_owner_pairs(0, Some(0), Some(0));
    let bad_more = homes_owned(&rows, vars3.as_slice(), more.as_slice());
    proof {
        assert forall|x: usize| !#[trigger] spec_owned(rows, 1, x) by {
            if spec_owned(rows, 1, x) {
                let i = choose|i: int| 0 <= i < rows.owner@.len() && #[trigger] spec_owner_row(rows, i, 1, x);
                assert(i == 0);
            }
        }
        assert(!spec_home_owned(rows, vars3@[1], more@[1].1));
        assert(!bad_more);
    }
}

} // verus!

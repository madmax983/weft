//! # L-input. The input facts of the places are the inputs of the verified rules
//!
//! Track P, "The input facts as built" (`docs/plan/core-ir.md` 6). The
//! bridge (`weft_check::bridge::each_fact`) gives the spec its input facts
//! from the tables `t`. The facts of the places come from the verified
//! `input_facts::place_facts` and `input_facts::step_pairs`. The verified
//! rules read the places in the form `WFacts` (`copies::w_facts` of the rows
//! `tables::fact_rows`), and their spec functions name the input relations
//! "as the bridge gives them": `w0301::s_parent`, `s_unstable`,
//! `s_wildcard`, `s_one_place`, `w0301::s_step_alias` and
//! `sig_rules::s_step_within`. This file proves that the bridge gives
//! exactly these relations:
//!
//! * `thm_input_places`: on the rows of the tables and the `WFacts` of the
//!   rows, the flags of `place_facts` are `s_unstable`, `s_wildcard` and
//!   `s_one_place`, each parent of the tables is `s_parent`, and the pairs
//!   of `step_pairs` with the flag `alias` (or `within`) are exactly
//!   `w0301::s_step_alias` (or `sig_rules::s_step_within`).
//! * `ex_input_places_not_vacuous`: a vacuity guard. A root with the fields
//!   0 and 1 and an element below field 0: the bridge gives
//!   `step_alias` for each field with itself and not for the two fields,
//!   and `unstable` for the element only.

use vstd::prelude::*;
use crate::copies::*;
use crate::ids::*;
use crate::input_facts::*;
use crate::places::{Step, StepKind};
use crate::tables::*;
use crate::w0301::{WFacts, s_parent, s_unstable, s_wildcard, s_one_place};

verus! {

/// The bridge gives `step_alias(p, q)`: a pair of `sp` with the flag
/// `alias`.
pub open spec fn s_emits_alias(sp: Seq<StepPair>, p: int, q: int) -> bool {
    exists|k: int| 0 <= k < sp.len() && (#[trigger] sp[k]).a as int == p && sp[k].b as int == q && sp[k].alias
}

/// The bridge gives `step_within(p, q)`: a pair of `sp` with the flag
/// `within`.
pub open spec fn s_emits_within(sp: Seq<StepPair>, p: int, q: int) -> bool {
    exists|k: int| 0 <= k < sp.len() && (#[trigger] sp[k]).a as int == p && sp[k].b as int == q && sp[k].within
}

/// `parent(p, q)` of the tables: the bridge gives it for each place with
/// a parent.
pub open spec fn s_parent_of(t: Tables, p: int, q: int) -> bool {
    0 <= p < t.places@.len() && match t.places@[p].parent {
        Some(x) => x.spec_ix() as int == q,
        None => false,
    }
}

/// **The input facts of the places are the inputs of the verified rules.**
pub proof fn thm_input_places(t: Tables, r: FactRows, w: WFacts, pf: Seq<PlaceFacts>, sp: Seq<StepPair>)
    requires
        spec_rows_of(t, r),
        spec_w_of(r, w),
        pf.len() == t.places@.len(),
        forall|k: int| 0 <= k < t.places@.len() ==> s_place_facts(t, k, #[trigger] pf[k]),
        s_step_pairs(t, sp),
    ensures
        w.places@.len() == t.places@.len(),
        forall|p: int|
            0 <= p < t.places@.len() ==> {
                &&& (#[trigger] pf[p]).unstable == s_unstable(w, p)
                &&& pf[p].wildcard == s_wildcard(w, p)
                &&& pf[p].one_place == s_one_place(w, p)
                &&& pf[p].param_rooted == s_param_rooted(t, p)
            },
        forall|p: int, q: int| #[trigger] s_parent(w, p, q) == s_parent_of(t, p, q),
        forall|p: int, q: int| #[trigger] s_emits_alias(sp, p, q) == crate::w0301::s_step_alias(w, p, q),
        forall|p: int, q: int| #[trigger] s_emits_within(sp, p, q) == crate::sig_rules::s_step_within(w, p, q),
{
    assert forall|p: int, q: int| #[trigger] s_emits_alias(sp, p, q) == crate::w0301::s_step_alias(w, p, q) by {
        if s_emits_alias(sp, p, q) {
            let k = choose|k: int| 0 <= k < sp.len() && (#[trigger] sp[k]).a as int == p && sp[k].b as int == q
                && sp[k].alias;
            assert(s_step_alias(t, p, q));
        }
        if crate::w0301::s_step_alias(w, p, q) {
            assert(s_step_alias(t, p, q));
        }
    }
    assert forall|p: int, q: int| #[trigger] s_emits_within(sp, p, q) == crate::sig_rules::s_step_within(w, p, q) by {
        if s_emits_within(sp, p, q) {
            let k = choose|k: int| 0 <= k < sp.len() && (#[trigger] sp[k]).a as int == p && sp[k].b as int == q
                && sp[k].within;
            assert(s_step_within(t, p, q));
        }
        if crate::sig_rules::s_step_within(w, p, q) {
            assert(s_step_within(t, p, q));
        }
    }
}

/// **The input facts of the places are not vacuous.** The parameter root
/// `p0`, its fields `p1` (field 0) and `p2` (field 1), and the element
/// `p3` below `p1`. The bridge gives `step_alias(p1, p1)` and not
/// `step_alias(p1, p2)`, `unstable(p3)` and not `unstable(p1)`, and
/// `param_rooted(p0)`.
pub fn ex_input_places_not_vacuous() {
    let e0: Vec<(NodeId, NodeId)> = Vec::new();
    let e1: Vec<(VarId, PlaceId)> = Vec::new();
    let e2: Vec<(NodeId, PlaceId)> = Vec::new();
    let e3: Vec<(NodeId, CapId)> = Vec::new();
    let e4: Vec<(CapId, PlaceId)> = Vec::new();
    let e5: Vec<(VarId, NodeId)> = Vec::new();
    let e6: Vec<(PlaceId, VarId)> = Vec::new();
    let e7: Vec<(PlaceId, NodeId)> = Vec::new();
    let e8: Vec<(TaskId, NodeId)> = Vec::new();
    let e9: Vec<(TaskId, VarId)> = Vec::new();
    let e10: Vec<(NodeId, VarId)> = Vec::new();
    let e11: Vec<(NodeId, PlaceId, u32)> = Vec::new();
    let e12: Vec<NodeId> = Vec::new();
    let e13: Vec<CapId> = Vec::new();
    let e14: Vec<(TaskId, PlaceId)> = Vec::new();
    let e15: Vec<(TaskId, TaskId)> = Vec::new();
    let e16: Vec<TaskId> = Vec::new();
    let e17: Vec<PlaceId> = Vec::new();
    let e18: Vec<(NodeId, u32, PlaceId)> = Vec::new();
    let e19: Vec<(NodeId, u32)> = Vec::new();
    let f0 = Step { kind: StepKind::Field { id: 0 }, unstable: false };
    let f1 = Step { kind: StepKind::Field { id: 1 }, unstable: false };
    let el = Step { kind: StepKind::Elem, unstable: true };
    let s0: Vec<Step> = Vec::new();
    let mut s1: Vec<Step> = Vec::new();
    s1.push(f0);
    let mut s2: Vec<Step> = Vec::new();
    s2.push(f1);
    let mut s3: Vec<Step> = Vec::new();
    s3.push(f0);
    s3.push(el);
    let mut places: Vec<TPlace> = Vec::new();
    places.push(TPlace { root: RootId(0), parent: None, steps: s0, display: String::new(), wild_base: None, one: None });
    places.push(TPlace { root: RootId(0), parent: Some(PlaceId(0)), steps: s1, display: String::new(), wild_base: None, one: None });
    places.push(TPlace { root: RootId(0), parent: Some(PlaceId(0)), steps: s2, display: String::new(), wild_base: None, one: None });
    places.push(TPlace { root: RootId(0), parent: Some(PlaceId(1)), steps: s3, display: String::new(), wild_base: None, one: None });
    let mut root_kinds: Vec<RootKind> = Vec::new();
    root_kinds.push(RootKind::Param);
    let t = Tables {
        nodes: 0,
        roots: 1,
        tasks: 0,
        caps: 0,
        places: places.as_slice(),
        vars: Vec::new(),
        root_kinds,
        task_kinds: Vec::new(),
        cfg_edge: e0.as_slice(),
        points_into: e1.as_slice(),
        mutates_at: e2.as_slice(),
        releases_at: e2.as_slice(),
        lends_mut: e2.as_slice(),
        performs_at: e3.as_slice(),
        performs_once_at: e3.as_slice(),
        resumes_at: e3.as_slice(),
        footprint: e4.as_slice(),
        rebound_at: e5.as_slice(),
        uses: e5.as_slice(),
        moved_at: e5.as_slice(),
        scope_end: e5.as_slice(),
        overwrites: e5.as_slice(),
        unset_at: e5.as_slice(),
        empty_at: e5.as_slice(),
        unwound_at: e5.as_slice(),
        rest_linear: e5.as_slice(),
        renews_at: e5.as_slice(),
        spared_at: e5.as_slice(),
        owner: e6.as_slice(),
        moved_part: e7.as_slice(),
        spawned_at: e8.as_slice(),
        captures: e9.as_slice(),
        writes_via: e10.as_slice(),
        call_arg: e11.as_slice(),
        may_abort: e12.as_slice(),
        multi_at: e12.as_slice(),
        clause_multi: e13.as_slice(),
        body_multi: e13.as_slice(),
        reads_at: e2.as_slice(),
        joined_at: e8.as_slice(),
        task_reads: e14.as_slice(),
        task_writes: e14.as_slice(),
        mut_through: e9.as_slice(),
        kept: e14.as_slice(),
        spawns_in: e15.as_slice(),
        opaque: e16.as_slice(),
        declared_mut: e17.as_slice(),
        shared_root: e17.as_slice(),
        call_mut: e11.as_slice(),
        arg_at: e18.as_slice(),
        param_in: e18.as_slice(),
        uniq_param: e19.as_slice(),
        arg_aliased: e19.as_slice(),
        ref_at: e2.as_slice(),
        ref_in: e2.as_slice(),
    };
    let pf = place_facts(&t);
    let sp = step_pairs(&t);
    proof {
        assert(s_place_facts(t, 0, pf@[0]));
        assert(s_place_facts(t, 1, pf@[1]));
        assert(s_place_facts(t, 3, pf@[3]));
        assert(pf@[0].param_rooted);
        assert(!pf@[1].unstable);
        assert(t.places@[3].steps@.last() == el);
        assert(pf@[3].unstable);
        assert(t.places@[1].steps@.last() == f0);
        assert(t.places@[2].steps@.last() == f1);
        assert(s_step_alias(t, 1, 1));
        assert(s_has_pair(sp@, 1, 1));
        let k = choose|k: int| 0 <= k < sp@.len() && (#[trigger] sp@[k]).a as int == 1 && sp@[k].b as int == 1;
        assert(sp@[k].alias);
        assert(s_emits_alias(sp@, 1, 1));
        assert(!s_step_alias(t, 1, 2));
        assert(!s_step_within(t, 1, 2));
        assert(!s_emits_alias(sp@, 1, 2)) by {
            if s_emits_alias(sp@, 1, 2) {
                let j = choose|j: int| 0 <= j < sp@.len() && (#[trigger] sp@[j]).a as int == 1 && sp@[j].b as int == 2
                    && sp@[j].alias;
                assert(s_step_alias(t, 1, 2));
            }
        }
    }
}

} // verus!

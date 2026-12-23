//! # L-names. The effect names of the checker
//!
//! Track P, "The effect names and the input flags as built"
//! (`docs/plan/core-ir.md` 6). The checker decides W0702, W0705, W0805,
//! W0803, W0801 and W0802 with the verified `eff_names::effect_rules`. Its
//! postcondition `s_hits_exact` says that each result is exactly the
//! relation of `spec/weft.dl` on the facts, with effects compared by name,
//! and that the row checks of `eff_rows` ran on numbers that are equal
//! exactly when the names are equal (`s_rows_ok`). This file joins them to
//! the mirror of `rows_link`:
//!
//! * `thm_w0702_names_model`: if the spec has no `unauthorized_effect(P, E)`
//!   on the facts, each effect that leaves the body has its name in the
//!   stated row, the row check passes on the numbers of the checker, and the
//!   mirror of the unit keeps the rules of the effects checker (so E1 and
//!   E4 hold for it, `rows_link::thm_rows_sound`).
//! * `thm_started_names_model`: the same for W0805 and W0803 and the row of
//!   the runtime.
//! * The vacuity guard `ex_effect_names_not_vacuous`: on small facts with
//!   real names, each rule gives a fact and leaves out another fact.

use vstd::prelude::*;
use crate::eff_embed::spec_eff_ok;
use crate::eff_names::*;
use crate::eff_rows::*;
use crate::ids::*;
use crate::rows_link::{r_effs_ok, rows_mirror, thm_started_sound, thm_w0702_sound};

verus! {

/// A list of facts that has no fact is empty.
proof fn lemma_none<T>(s: Seq<T>)
    requires
        forall|x: T| !#[trigger] s.contains(x),
    ensures
        s.len() == 0,
{
    if s.len() > 0 {
        assert(s.contains(s[0]));
    }
}

/// **W0702 in the effects model.** If the spec has no
/// `unauthorized_effect(P, E)` on the facts of a body with a signature,
/// then the name of each effect that leaves the body is a stated name, the
/// row check of `eff_rows` passes on the numbers of the checker, and the
/// mirror of the unit keeps the rules of the effects checker.
pub proof fn thm_w0702_names_model(t: EffTables, h: EffHits)
    requires
        s_hits_exact(t, h),
        t.has_signature,
        forall|x: (NodeId, Seq<char>)| !#[trigger] s_unauthorized_effect(t, x),
    ensures
        forall|j: int| 0 <= j < t.escapes_at@.len() ==> sv1(t.declared_effect@).contains(#[trigger] sn2(t.escapes_at@)[j]),
        spec_row_ok(h.row@, h.performs@),
        spec_eff_ok(rows_mirror(h.row@, h.performs@, h.effects as nat)),
{
    assert forall|x: (NodeId, Seq<char>)| !#[trigger] sv2(h.unauthorized_effect@).contains(x) by {}
    lemma_none(sv2(h.unauthorized_effect@));
    assert(h.unauthorized_effect@.len() == sv2(h.unauthorized_effect@).len());
    thm_w0702_sound(h.row@, h.performs@, h.effects as nat);
    assert forall|j: int| 0 <= j < t.escapes_at@.len() implies sv1(t.declared_effect@).contains(
        #[trigger] sn2(t.escapes_at@)[j],
    ) by {
        let x = sv2(t.escapes_at@)[j];
        assert(sv2(t.escapes_at@).contains(x));
        assert(!s_unauthorized_effect(t, x));
    }
}

/// **W0805 and W0803 in the effects model.** If the spec has no
/// `unhandled_effect(P, E)` and no `embedded_effect(P, E)` on the facts of a
/// body that the runtime starts, the row check of the runtime passes on the
/// numbers of the checker, and the mirror of the body with the row of the
/// runtime keeps the rules of the effects checker.
pub proof fn thm_started_names_model(t: EffTables, h: EffHits)
    requires
        s_hits_exact(t, h),
        t.started,
        forall|x: (NodeId, Seq<char>)| !#[trigger] s_unhandled_effect(t, x),
        forall|x: (NodeId, Seq<char>)| !#[trigger] s_embedded_effect(t, x),
    ensures
        spec_row_ok(spec_runtime_row(h.std_row@, t.no_runtime), h.performs@),
        spec_eff_ok(rows_mirror(spec_runtime_row(h.std_row@, t.no_runtime), h.performs@, h.effects as nat)),
{
    assert forall|x: (NodeId, Seq<char>)| !#[trigger] sv2(h.unhandled_effect@).contains(x) by {}
    assert forall|x: (NodeId, Seq<char>)| !#[trigger] sv2(h.embedded_effect@).contains(x) by {}
    lemma_none(sv2(h.unhandled_effect@));
    lemma_none(sv2(h.embedded_effect@));
    assert(h.unhandled_effect@.len() == sv2(h.unhandled_effect@).len());
    assert(h.embedded_effect@.len() == sv2(h.embedded_effect@).len());
    thm_started_sound(h.std_row@, t.no_runtime, h.performs@, h.effects as nat);
}

/// A name of one character.
fn name1(c: char) -> (s: String)
    ensures
        s@ == seq![c],
{
    let mut s = String::new();
    s.push(c);
    proof {
        assert(s@ =~= seq![c]);
    }
    s
}

/// **The rules of the effect names are not vacuous.** A body with a
/// signature states `a` and performs `a` at node 1 and `b` at node 2: W0702
/// for `b` only. The runtime serves `b`: W0805 for `a` only. A library has
/// a handler of `b` with no clause that performs `b`: W0801. A function
/// value at the argument 0 of node 3 performs `a` and `b`, and the
/// parameter allows `a`: W0705 for `b` only.
pub fn ex_effect_names_not_vacuous() {
    let b = name1('b');
    let mut declared: Vec<String> = Vec::new();
    declared.push(name1('a'));
    let mut escapes: Vec<(NodeId, String)> = Vec::new();
    escapes.push((NodeId(1), name1('a')));
    escapes.push((NodeId(2), name1('b')));
    let mut std: Vec<String> = Vec::new();
    std.push(name1('b'));
    let mut fa: Vec<(NodeId, u32, String)> = Vec::new();
    fa.push((NodeId(3), 0, name1('a')));
    fa.push((NodeId(3), 0, name1('b')));
    let mut pe: Vec<(NodeId, u32, String)> = Vec::new();
    pe.push((NodeId(3), 0, name1('a')));
    let h0 = THandler { effect: b, sim_root: false };
    let mut handlers: Vec<&THandler> = Vec::new();
    handlers.push(&h0);
    let cp: Vec<(HandlerId, String)> = Vec::new();
    let sims: Vec<NodeId> = Vec::new();
    let none3: Vec<(NodeId, u32, String)> = Vec::new();
    let t = EffTables {
        has_signature: true,
        library: true,
        started: true,
        no_runtime: false,
        declared_effect: declared.as_slice(),
        escapes_at: escapes.as_slice(),
        std_effects: std.as_slice(),
        handlers,
        clause_performs: cp.as_slice(),
        sim_run_at: sims.as_slice(),
        fn_arg_effect: fa.as_slice(),
        param_effect: pe.as_slice(),
        fn_flow_effect: none3.as_slice(),
        flow_effect: none3.as_slice(),
    };
    let ghost ga = seq!['a'];
    let ghost gb = seq!['b'];
    proof {
        assert(ga != gb) by {
            assert(ga[0] != gb[0]);
        }
        // The relations of the spec on the facts.
        assert(sv2(t.escapes_at@)[0] == (NodeId(1), ga));
        assert(sv2(t.escapes_at@)[1] == (NodeId(2), gb));
        assert(sv1(t.declared_effect@)[0] == ga);
        assert(sv1(t.std_effects@)[0] == gb);
        assert(sv1(t.declared_effect@) =~= seq![ga]);
        assert(sv1(t.std_effects@) =~= seq![gb]);
        assert(s_unauthorized_effect(t, (NodeId(2), gb)));
        assert(!sv1(t.declared_effect@).contains(gb)) by {
            if sv1(t.declared_effect@).contains(gb) {
                let k = choose|k: int| 0 <= k < sv1(t.declared_effect@).len() && sv1(t.declared_effect@)[k] == gb;
                assert(k == 0);
            }
        }
        assert(!s_unauthorized_effect(t, (NodeId(1), ga)));
        assert(s_unhandled_effect(t, (NodeId(1), ga))) by {
            if sv1(t.std_effects@).contains(ga) {
                let k = choose|k: int| 0 <= k < sv1(t.std_effects@).len() && sv1(t.std_effects@)[k] == ga;
                assert(k == 0);
            }
        }
        assert(!s_unhandled_effect(t, (NodeId(2), gb)));
        assert(snh(t.handlers@) =~= seq![gb]);
        assert(s_handler_effect(t, HandlerId(0)) == gb);
        assert(s_root_handler_in_lib(t, HandlerId(0)));
        assert(!s_root_handler_in_lib(t, HandlerId(1)));
        assert(sv3(t.fn_arg_effect@)[1] == (NodeId(3), 0u32, gb));
        assert(sv3(t.param_effect@)[0] == (NodeId(3), 0u32, ga));
        assert(s_arg_effect_outside(t, (NodeId(3), 0u32, gb))) by {
            if sv3(t.param_effect@).contains((NodeId(3), 0u32, gb)) {
                let k = choose|k: int| 0 <= k < sv3(t.param_effect@).len() && sv3(t.param_effect@)[k] == (NodeId(3), 0u32, gb);
                assert(k == 0);
            }
        }
        assert(sv3(t.fn_arg_effect@)[0] == (NodeId(3), 0u32, ga));
        assert(!s_arg_effect_outside(t, (NodeId(3), 0u32, ga)));
    }
    let h = match effect_rules(&t) {
        Some(h) => h,
        None => return,
    };
    proof {
        // The checker gives the facts of the spec, and no other facts.
        assert(sv2(h.unauthorized_effect@).contains((NodeId(2), gb)));
        assert(!sv2(h.unauthorized_effect@).contains((NodeId(1), ga)));
        assert(sv2(h.unhandled_effect@).contains((NodeId(1), ga)));
        assert(!sv2(h.unhandled_effect@).contains((NodeId(2), gb)));
        assert(h.root_handler_in_lib@.contains(HandlerId(0)));
        assert(sv3(h.arg_effect_outside@).contains((NodeId(3), 0u32, gb)));
        assert(!sv3(h.arg_effect_outside@).contains((NodeId(3), 0u32, ga)));
        // The numbers of the names: `a` and `b` have different numbers.
        assert(h.row@[0] != h.performs@[1]);
        assert(h.row@[0] == h.performs@[0]);
    }
}

} // verus!

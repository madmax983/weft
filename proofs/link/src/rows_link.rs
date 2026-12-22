//! # L5: the effect-row checks and the effects model (E1, E4)
//!
//! `crates/weft-verified/src/eff_rows.rs` has the row checks that the
//! checker runs for W0702, W0805 and W0803 (`eff_names::effect_rules`, on
//! the numbers of the effect names): `row_outside` and `started_check`.
//! The checker decides W0705 on the facts `(P, I, E)` directly
//! (`eff_names::outside3`); for one key `(P, I)` that is the same
//! condition as `spec_row_ok` on the row of the key. A check passes exactly when `spec_row_ok(row, performs)`
//! holds: each effect that leaves the unit (`performs`) is in the row that
//! the code around the unit serves (`row`).
//!
//! This file builds a mirror of a unit (`rows_mirror`, a `VProg` of L4) and
//! proves:
//!
//! * `lemma_rows_mirror`: the mirror keeps the rules of the effects checker
//!   (`spec_eff_ok`) exactly when `spec_row_ok` holds.
//! * `thm_rows_sound`: if `spec_row_ok` holds, no execution of the embedding
//!   of the mirror reaches an error state, and E1 (effect safety: no
//!   perform without a handler) and E4 (lexical resolution: a perform goes
//!   to the handler that made its capability) hold for each execution.
//! * `thm_w0702_sound`: the result of `row_outside` is empty, so the
//!   conclusion of `thm_rows_sound` holds for the row (W0702 with the
//!   stated row; `names_link::thm_w0702_names_model` joins it to the facts).
//! * `thm_started_sound`: the two results of `started_check` are empty
//!   (no W0805, no W0803), so the conclusion holds for the row of the runtime
//!   (the standard effects, or no effect with no runtime).
//!
//! The mirror of a unit with row `r` (length `n`) and performs `p` (length `m`):
//!
//! ```text
//!   block i < n    (harness)  handle r[i] { clause n + 1 + i } in block i + 1; return
//!   block n        (the unit) perform (cap of p[0]); ...; perform (cap of p[m - 1]); return
//!   block n + 1 + i (clause)  resume; return
//! ```
//!
//! Block 0 is `main`. Block `i` has the capabilities of `r[0 .. i]`, so the
//! unit has one capability for each effect of the row, in the order of the
//! row. The capability of a perform of effect `e` is the index of `e` in the
//! row, or `n` (no capability) if the row does not hold `e`. Each effect of
//! the mirror has one `once` operation.
//!
//! Limits: the mirror has only the performs of the unit that leave it, not
//! its CFG, its local handlers or its linear values (the L4 mirror has
//! those). The facts that give the performs (`escapes_at`, `fn_arg_effect`,
//! `fn_flow_effect`) and the rows (`declared_effect`, `param_effect`,
//! `flow_effect`) come from the fact generator, which is not verified.

use vstd::prelude::*;
use crate::eff_embed::*;
use crate::eff_rows::*;
use crate::eff_link::{embed_eff, lemma_eff_check};
use crate::effects::model::*;
use crate::effects::lexical::{e1_effect_safety, e4_lexical_resolution, resolves_to, minted_at};
use crate::effects::safety::soundness;

verus! {

// ---------------------------------------------------------------------------
// The mirror of a unit
// ---------------------------------------------------------------------------

/// The capabilities of block `i`: the effects `row[0 .. i]`.
pub open spec fn r_env(row: Seq<usize>, i: int) -> Seq<nat> {
    Seq::new(i as nat, |j: int| row[j] as nat)
}

/// The capability of a perform of effect `e`: its index in the row, or the
/// length of the row if the row does not hold `e`.
pub open spec fn r_cap(row: Seq<usize>, e: usize) -> nat {
    if row.contains(e) {
        (choose|i: int| 0 <= i < row.len() && row[i] == e) as nat
    } else {
        row.len()
    }
}

/// An annotation with no linear value.
pub open spec fn r_ann(env: Seq<nat>, k: bool) -> VAnn {
    VAnn { env, lin: Seq::empty(), k }
}

/// A node.
pub open spec fn r_node(instr: VInstr, succ: Seq<nat>, env: Seq<nat>, k: bool) -> VNode {
    VNode { instr, succ, ann: r_ann(env, k) }
}

/// A block with no slots, no returned capability and no linear parameter.
pub open spec fn r_block(env: Seq<nat>, kmode: Option<OpMode>, nodes: Seq<VNode>) -> VBlock {
    VBlock { sig: VSig { caps: env, rets: Seq::empty(), kmode, lins: Seq::empty(), rups: None, kept: seq![], stops: seq![], near: false }, nslots: 0, nodes }
}

/// Harness block `i < n`: it handles `row[i]` around block `i + 1`.
pub open spec fn r_handle_block(row: Seq<usize>, i: int) -> VBlock {
    let n = row.len() as int;
    let env = r_env(row, i);
    r_block(
        env,
        None,
        seq![
            r_node(
                VInstr::Handle { eff: row[i] as nat, clauses: seq![(n + 1 + i) as nat], body: (i + 1) as nat, moves: seq![] },
                seq![1nat],
                env,
                false,
            ),
            r_node(VInstr::Return, Seq::empty(), env, false),
        ],
    )
}

/// The unit: it performs the effect of each perform, then returns.
pub open spec fn r_unit_block(row: Seq<usize>, performs: Seq<usize>) -> VBlock {
    let m = performs.len() as int;
    let env = r_env(row, row.len() as int);
    r_block(
        env,
        None,
        Seq::new(
            (m + 1) as nat,
            |j: int|
                if j < m {
                    r_node(VInstr::Perform { cap: r_cap(row, performs[j]), op: 0 }, seq![(j + 1) as nat], env, false)
                } else {
                    r_node(VInstr::Return, Seq::empty(), env, false)
                },
        ),
    )
}

/// The clause of the handler of harness block `i`: it resumes, then returns.
pub open spec fn r_clause_block(row: Seq<usize>, i: int) -> VBlock {
    let env = r_env(row, i);
    r_block(
        env,
        Some(OpMode::Once),
        seq![r_node(VInstr::Resume, seq![1nat], env, true), r_node(VInstr::Return, Seq::empty(), env, false)],
    )
}

/// The mirror of a unit with row `row` and performs `performs`. The effects
/// are `0 .. ne`, each with one `once` operation.
pub open spec fn rows_mirror(row: Seq<usize>, performs: Seq<usize>, ne: nat) -> VProg {
    let n = row.len() as int;
    VProg {
        effs: Seq::new(ne, |e: int| seq![OpMode::Once]),
        blocks: Seq::new(
            (2 * n + 1) as nat,
            |b: int|
                if b < n {
                    r_handle_block(row, b)
                } else if b == n {
                    r_unit_block(row, performs)
                } else {
                    r_clause_block(row, b - n - 1)
                },
        ),
        main: 0,
    }
}

/// Each effect of the row is an effect of the mirror.
pub open spec fn r_effs_ok(row: Seq<usize>, ne: nat) -> bool {
    forall|j: int| 0 <= j < row.len() ==> (#[trigger] row[j] as nat) < ne
}

// ---------------------------------------------------------------------------
// The mirror keeps the rules exactly when the row check passes
// ---------------------------------------------------------------------------

/// The capability of an effect of the row is an index of that effect.
proof fn lemma_cap(row: Seq<usize>, e: usize)
    ensures
        row.contains(e) ==> r_cap(row, e) < row.len() && row[r_cap(row, e) as int] == e,
        !row.contains(e) ==> r_cap(row, e) == row.len(),
{
}

/// The environment after a `handle` of harness block `i` is the
/// environment of block `i + 1` with the new capability.
proof fn lemma_env_push(row: Seq<usize>, i: int)
    requires
        0 <= i < row.len(),
    ensures
        r_env(row, i).push(row[i] as nat) == r_env(row, i + 1),
{
    assert(r_env(row, i).push(row[i] as nat) =~= r_env(row, i + 1));
}

/// The state after a node with no returned capability and no linear value
/// keeps the environment.
proof fn lemma_no_rets(p: VProg, env: Seq<nat>, eff: nat, body: nat)
    requires
        body < p.blocks.len(),
        p.blocks[body as int].sig.rets.len() == 0,
    ensures
        env + v_handle_rets(p, env, eff, body) == env,
{
    assert(env + v_handle_rets(p, env, eff, body) =~= env);
}

/// No effect of the mirror has a `multi` operation, and each has a `once` one.
proof fn lemma_modes(p: VProg, es: Seq<nat>, ne: nat)
    requires
        p.effs == Seq::new(ne, |e: int| seq![OpMode::Once]),
    ensures
        !v_any_mode(p, es, OpMode::Multi),
{
    if v_any_mode(p, es, OpMode::Multi) {
        let j = choose|j: int| 0 <= j < es.len() && #[trigger] v_has_mode(p, es[j], OpMode::Multi);
        let e = es[j];
        let o = choose|o: int| 0 <= o < p.effs[e as int].len() && #[trigger] p.effs[e as int][o] == OpMode::Multi;
        assert(p.effs[e as int] == seq![OpMode::Once]);
    }
}

/// Each block of the mirror keeps the rules if the row check passes.
proof fn lemma_blocks_ok(row: Seq<usize>, performs: Seq<usize>, ne: nat, b: int)
    requires
        r_effs_ok(row, ne),
        spec_row_ok(row, performs),
        0 <= b < 2 * row.len() + 1,
    ensures
        v_block_ok(rows_mirror(row, performs, ne), rows_mirror(row, performs, ne).blocks[b]),
{
    let p = rows_mirror(row, performs, ne);
    let n = row.len() as int;
    let vb = p.blocks[b];
    let empty_lin: Seq<Option<bool>> = Seq::empty();
    assert(v_entry(vb).lin =~= empty_lin);
    if b < n {
        let env = r_env(row, b);
        assert(vb == r_handle_block(row, b));
        let i0 = vb.nodes[0].instr;
        let body = (b + 1) as nat;
        let eff = row[b] as nat;
        let c = (n + 1 + b) as nat;
        assert(p.blocks[c as int] == r_clause_block(row, b));
        assert(p.blocks[body as int].sig.caps == r_env(row, b + 1));
        lemma_env_push(row, b);
        lemma_no_rets(p, env, eff, body);
        assert(eff < ne);
        assert(p.effs[eff as int] == seq![OpMode::Once]);
        assert(v_clause_ok(p, env, eff, c, 0));
        let clauses = seq![c];
        assert forall|o: int| 0 <= o < clauses.len() implies #[trigger] v_clause_ok(p, env, eff, clauses[o], o) by {
            assert(o == 0);
        }
        let after = v_post(p, vb.sig, vb.nodes[0].ann, i0);
        assert(v_remove_moves(vb.nodes[0].ann.lin, seq![]) =~= vb.nodes[0].ann.lin);
        assert(after == r_ann(env, false));
        lemma_modes(p, env, ne);
        assert(v_all_abortable(after.lin));
        assert(v_susp_ok(p, vb.sig, after, env, false));
        assert(v_handle_ok(p, vb.sig, vb.nodes[0].ann, eff, clauses, body, seq![]));
        assert(v_node_ok(p, vb, 0));
        assert(v_node_ok(p, vb, 1));
        assert forall|k: int| 0 <= k < vb.nodes.len() implies #[trigger] v_node_ok(p, vb, k) by {
            assert(k == 0 || k == 1);
        }
    } else if b == n {
        let env = r_env(row, n);
        let m = performs.len() as int;
        assert(vb == r_unit_block(row, performs));
        assert forall|k: int| 0 <= k < vb.nodes.len() implies #[trigger] v_node_ok(p, vb, k) by {
            if k < m {
                let e = performs[k];
                lemma_cap(row, e);
                assert(row.contains(e));
                let cap = r_cap(row, e);
                assert(env[cap as int] == e as nat);
                assert((e as nat) < ne);
                assert(p.effs[e as int] == seq![OpMode::Once]);
                assert(v_perform_ok(p, vb.sig, vb.nodes[k].ann, cap, 0));
                assert(vb.nodes[k + 1].ann == r_ann(env, false));
            }
        }
    } else {
        let i = b - n - 1;
        let env = r_env(row, i);
        assert(vb == r_clause_block(row, i));
        let after = v_post(p, vb.sig, vb.nodes[0].ann, VInstr::Resume);
        assert(after == r_ann(env, false));
        lemma_modes(p, env, ne);
        assert(v_susp_ok(p, vb.sig, after, env, false));
        assert(v_node_ok(p, vb, 0));
        assert(v_node_ok(p, vb, 1));
        assert forall|k: int| 0 <= k < vb.nodes.len() implies #[trigger] v_node_ok(p, vb, k) by {
            assert(k == 0 || k == 1);
        }
    }
}

/// **L5.** The mirror of a unit keeps the rules of the effects checker
/// exactly when each perform of the unit has its effect in the row.
pub proof fn lemma_rows_mirror(row: Seq<usize>, performs: Seq<usize>, ne: nat)
    requires
        r_effs_ok(row, ne),
    ensures
        spec_eff_ok(rows_mirror(row, performs, ne)) == spec_row_ok(row, performs),
{
    let p = rows_mirror(row, performs, ne);
    let n = row.len() as int;
    if spec_row_ok(row, performs) {
        assert(p.blocks[0].sig.caps =~= Seq::<nat>::empty()) by {
            if n > 0 {
                assert(p.blocks[0] == r_handle_block(row, 0));
            } else {
                assert(p.blocks[0] == r_unit_block(row, performs));
            }
        }
        assert forall|b: int| 0 <= b < p.blocks.len() implies #[trigger] v_block_ok(p, p.blocks[b]) by {
            lemma_blocks_ok(row, performs, ne, b);
        }
    } else {
        let j = choose|j: int| 0 <= j < performs.len() && !row.contains(#[trigger] performs[j]);
        let vb = p.blocks[n];
        assert(vb == r_unit_block(row, performs));
        lemma_cap(row, performs[j]);
        assert(vb.nodes[j].instr == VInstr::Perform { cap: n as nat, op: 0 });
        assert(vb.nodes[j].ann.env.len() == n);
        assert(!v_node_ok(p, vb, j));
        assert(!v_block_ok(p, vb));
    }
}

// ---------------------------------------------------------------------------
// The theorems
// ---------------------------------------------------------------------------

/// **L5 soundness.** If each perform of the unit has its effect in the row,
/// no execution of the embedding of its mirror reaches an error state. E1:
/// no state has a perform with no handler (`err_unhandled`) or a malformed
/// instruction. E4: no perform uses a dead capability, and each perform
/// goes to the one handler that made its capability.
pub proof fn thm_rows_sound(row: Seq<usize>, performs: Seq<usize>, ne: nat, tr: Seq<State>)
    requires
        r_effs_ok(row, ne),
        spec_row_ok(row, performs),
        is_trace(embed_eff(rows_mirror(row, performs, ne)), tr),
        tr[0] == init(embed_eff(rows_mirror(row, performs, ne))),
    ensures
        forall|i: int| 0 <= i < tr.len() ==> !#[trigger] error(embed_eff(rows_mirror(row, performs, ne)), tr[i]),
        forall|i: int|
            0 <= i < tr.len() ==> !#[trigger] err_unhandled(embed_eff(rows_mirror(row, performs, ne)), tr[i]),
        forall|i: int|
            0 <= i < tr.len() ==> !#[trigger] err_malformed(embed_eff(rows_mirror(row, performs, ne)), tr[i]),
        forall|i: int|
            0 <= i < tr.len() ==> !#[trigger] err_dead_cap(embed_eff(rows_mirror(row, performs, ne)), tr[i]),
        forall|i: int|
            0 <= i < tr.len() - 1 && #[trigger] step_perform(embed_eff(rows_mirror(row, performs, ne)), tr[i], tr[i + 1])
                ==> exists|m: int|
                resolves_to(embed_eff(rows_mirror(row, performs, ne)), tr, i, m) && forall|m2: int|
                    #[trigger] minted_at(
                        embed_eff(rows_mirror(row, performs, ne)),
                        tr,
                        m2,
                        tf(tr[i]).env[instr_at(embed_eff(rows_mirror(row, performs, ne)), tf(tr[i]))->Perform_cap as int],
                    ) ==> m2 == m,
{
    let pr = embed_eff(rows_mirror(row, performs, ne));
    lemma_rows_mirror(row, performs, ne);
    lemma_eff_check(rows_mirror(row, performs, ne));
    soundness(pr, tr);
    e1_effect_safety(pr, tr);
    e4_lexical_resolution(pr, tr);
}

/// **L5, W0702 and W0705.** If `row_outside(row, performs)` gives no index,
/// the mirror of the unit keeps the rules, and `thm_rows_sound` holds for it.
pub proof fn thm_w0702_sound(row: Seq<usize>, performs: Seq<usize>, ne: nat)
    requires
        r_effs_ok(row, ne),
        performs.len() < usize::MAX,
        spec_outside(row, performs).len() == 0,
    ensures
        spec_row_ok(row, performs),
        spec_eff_ok(rows_mirror(row, performs, ne)),
{
    lemma_outside_empty(row, performs);
    lemma_rows_mirror(row, performs, ne);
}

/// **L5, W0805 and W0803.** If `started_check` gives no W0805 and no W0803,
/// the mirror of the body with the row of the runtime keeps the rules, and
/// `thm_rows_sound` holds for it: each effect that leaves `main` or a test
/// reaches a root handler of the runtime.
pub proof fn thm_started_sound(std_row: Seq<usize>, no_runtime: bool, performs: Seq<usize>, ne: nat)
    requires
        r_effs_ok(std_row, ne),
        performs.len() < usize::MAX,
        spec_unhandled(std_row, performs).len() == 0,
        spec_embedded(std_row, no_runtime, performs).len() == 0,
    ensures
        spec_row_ok(spec_runtime_row(std_row, no_runtime), performs),
        spec_eff_ok(rows_mirror(spec_runtime_row(std_row, no_runtime), performs, ne)),
{
    lemma_started(std_row, no_runtime, performs);
    lemma_rows_mirror(spec_runtime_row(std_row, no_runtime), performs, ne);
}

// ---------------------------------------------------------------------------
// Vacuity guards
// ---------------------------------------------------------------------------

/// A unit with the row `[3, 5]` performs `5`, `3` and `5`: the row check
/// passes, and the mirror keeps the rules.
pub proof fn ex_rows_ok()
    ensures
        spec_eff_ok(rows_mirror(seq![3usize, 5usize], seq![5usize, 3usize, 5usize], 6)),
{
    let row = seq![3usize, 5usize];
    let performs = seq![5usize, 3usize, 5usize];
    assert(row[1] == 5usize);
    assert(row[0] == 3usize);
    assert(row.contains(5usize));
    assert(row.contains(3usize));
    assert(spec_row_ok(row, performs));
    lemma_rows_mirror(row, performs, 6);
}

/// The unit performs `4`, and the row is `[3]` (W0702): the row check fails,
/// and the mirror does not keep the rules.
pub proof fn ex_rows_rejected()
    ensures
        !spec_eff_ok(rows_mirror(seq![3usize], seq![4usize], 6)),
{
    let row = seq![3usize];
    let performs = seq![4usize];
    assert(!row.contains(4usize));
    assert(performs[0] == 4usize);
    assert(!row.contains(performs[0]));
    assert(!spec_row_ok(row, performs));
    lemma_rows_mirror(row, performs, 6);
}

/// `main` with no runtime performs the standard effect `0` (W0803): the
/// check fails, and the mirror with the row of the runtime does not keep
/// the rules. With a runtime, the same body passes.
pub proof fn ex_started()
    ensures
        !spec_eff_ok(rows_mirror(spec_runtime_row(seq![0usize], true), seq![0usize], 1)),
        spec_eff_ok(rows_mirror(spec_runtime_row(seq![0usize], false), seq![0usize], 1)),
{
    let std_row = seq![0usize];
    let performs = seq![0usize];
    let e: Seq<usize> = Seq::empty();
    assert(spec_runtime_row(std_row, true) == e);
    assert(!e.contains(0usize));
    assert(performs[0] == 0usize);
    assert(!e.contains(performs[0]));
    assert(!spec_row_ok(e, performs));
    lemma_rows_mirror(e, performs, 1);
    assert(std_row[0] == 0usize);
    assert(spec_row_ok(std_row, performs));
    lemma_rows_mirror(std_row, performs, 1);
}

} // verus!

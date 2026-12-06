# Proofs

Verus proofs for Weft Phase 1. The pinned Verus revision is in `VERUS_VERSION`.

| Crate | Content | Status |
| --- | --- | --- |
| `borrowing/` | Soundness of group borrowing: places, calls, branches and loops, captured references, inline layout, task separation, progress. | B1-B5, B1+ (frees, borrows of a path), B2+ (closure values as call arguments), B3 to B1, B4+ (tasks by accesses), B1m (a set of groups for each reference) and gap 4 (modular soundness of a callee body) and wildcard places (a down-closed set of groups, rule 4 for the own argument) proved (347 verified). See `borrowing/README.md`. |
| `effects/` | Soundness of algebraic effects: effect safety, one-shot, abort, lexical handlers, multi-shot restriction, progress. | E1-E5 proved, with the mode `Fail` (no continuation, W0504) (182 verified). See `effects/README.md`. |
| `lean/` | Track M (ADR 0018): the core IR, its machine and the proof of M-SAFE (an accepted program reaches no UB) in Lean 4. | M0 to M4, M5 in progress (the project and its checks, the IR and its rules, the machine with its differential test, the spec in Lean with a proved evaluator, the typing judgement and FactsOf with their corpus checks, the init analysis, Hoare triples, the frame invariant and the stack invariant of the scalar fragment with calls of function items). See `lean/README.md`. |
| `link/` | B6: the exec core agrees with the models (places, dataflow, lifecycle, W0405, the effects fragment, the effect rows and the decision core of their facts, W0313, the summary check, a set of groups for each reference, rule R-LATE of a resume after the end of its clause, the translation validation of the borrowing mirror and of the effects mirror, the checks of its glue inputs, the verified copies of the facts). | Proved (1326 verified). See `link/README.md` for the gaps. |

The link (`link/`) covers the exec core. The glue in `rules.rs` is tested by agreement
with the Datalog spec: the checker and the spec run on the same facts. So agreement
cannot test the facts that sema emits. These facts are hypotheses of the link
(`facts_ok`, `bound_before_use`). Only tests check them: the sema unit tests, the
corpus diagnostics and the B6 lints that `crates/weft-check/tests/hypotheses.rs` runs.
The checker runs a verified translation validation on each borrowing mirror
(`crates/weft-verified/src/ir_refine.rs`, `link/src/refine_link.rs`): a mirror that the
proofs use has each edge, use and invalidation of the W0301 facts of the checker, so its
proof covers the facts that the checker decides on (`thm_glue_w0301`). It also runs a
verified translation validation on each effects mirror
(`crates/weft-verified/src/eff_refine.rs`, `link/src/eff_refine_link.rs`): a mirror that
passes `eff_check` and `eff_refines` holds the linear values and the continuation state
of the facts on which the checker computes W0601, W0602 and W0501, so these facts have
no such error in the body (`thm_glue_effects`). Both certificates also check the nodes
that are in no mirror body directly on the facts (`ir_rest`, `eff_rest`). The effects
mirror has no affine values and no closure values, and it does not compute `live_out`.
So the effects certificate checks W0302, W0502 and W0503 (and W0501 for each variable)
directly on the facts at the nodes of the body (`eff_refine::eff_moves`,
`thm_eff_moves_sound`): for these codes it is a check of the spec rules, not a proof on
the model. The instructions of the borrowing mirror against the IR are not validated.
`ret_ok` (part of `facts_ok`) holds for the `in` form of ADR 0005: the model anchors a
returned reference at an ancestor of its argument, and for a mirror that passes the
embedding check `ret_ok` is a lemma (`lemma_anchor_not_killed`). The flat forms of the facts that the
verified checks read (`WFacts`, `FactGraph`, `FlowFacts` and the map of each body) are
verified copies of one row form of the facts (`crates/weft-verified/src/copies.rs`,
`link/src/copies_link.rs`): each row is in the copy, and the copy has nothing else, so
the theorems are about the rows of the checker (`thm_copies_w0301_pruned`,
`thm_copies_effects_pruned`). Only the row form (`FnFacts::rows`, one line for each
relation) is not verified; a test compares it with the input facts of the spec.
`bound_before_use` and `no_gen_kill` hold on each corpus function with no
expected error (the lints of `hypotheses.rs`), but no proof shows them. See
`link/README.md`.

The exec core that the checker runs is in `crates/weft-verified`. It is verified too
(674 verified). See `crates/weft-verified/README.md` for the parts that the checker and
the interpreter use.

Run all proofs:

```bash
./verify-all.sh        # needs `verus` on PATH
```

## The link crate

`link/` includes the source files of `crates/weft-verified`, `borrowing/` and
`effects/` with `#[path]`. It does not copy them. It proves these links:

1. Places: for all places, if the B3 model kills a reference, rule 3 (the
   exec `invalidates`) invalidates it. For typed places without split steps,
   the two are equal. The model has no split steps. For split places, the
   link reads a split side as the elements step. Then, for typed places,
   rule 3 is the model predicate, minus the pairs with the two sides of one
   split. The B3 checker with rule 3 as its kill rule has no UB.
2. Dataflow: on B1 CFGs without closures, if W0301 accepts, the result of
   `propagate` gives an annotation that passes the B1 CFG checker. Thus no
   run has UB. Each accepted model annotation marks at least the fixpoint of
   `gen` minus `kill` invalid.
3. Lifecycle: each operation of `Continuation` and `Linear` is a step of the
   effects machine, with two differences for `multi` continuations. Each
   operation fails where the model step is an error.
4. The effects fragment (L4): if the exec check `eff_check` accepts a mirror
   of the effects fragment, the embedding of the mirror passes the effects
   checker. Thus E1 to E5 and `no_stuck` hold for it. The glue
   `weft_sema::factgen::eff_embed` makes the mirror from the facts; it is
   tested on the corpus, not proved.
5. The effect rows (L5): the checker decides W0702, W0705, W0805 and W0803
   with the verified `eff_rows::row_outside` and `eff_rows::started_check`.
   A check passes exactly when the mirror of the unit (a harness that handles
   each effect of the row, and the unit that performs each effect that
   leaves it) passes the effects checker. Thus E1 (effect safety) and E4
   (lexical resolution) hold for it.

Run it with `link/verify.sh`. It runs `link/check-copies.sh` first.

`link/README.md` gives the theorems and the gaps.

`verify-all.sh` verifies `borrowing`, `effects`, `link`, `crates/weft-verified` and `lean`. It
fails if one of them is missing, so the gate cannot pass without its proofs.

Rules for proof crates: no `assume`, no `admit`, no `external_body`, no new axioms.

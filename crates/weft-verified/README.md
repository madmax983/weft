# weft-verified

This crate is the verified core of the Weft checker. Verus proves the code.
A normal `cargo build` compiles the same code. The `verus!` macro removes the
specs and the proofs. The production checker and the interpreter call most of
these functions. `places::concat` is verified but not yet used.

## Verify

Put Verus on `PATH`. Use the revision in `proofs/VERUS_VERSION`.

From the workspace root, run:

```bash
verus crates/weft-verified/src/lib.rs --crate-type=lib
```

The result must be:

```text
verification results:: 1129 verified, 0 errors
```

The count is from track P stage P2 part 2 (2026-12-04), with all modules. Track P "W0405 against the task model" adds the module `task_conflict`. Track P gap 6 adds `w0301`. Track P stage P8 adds the closure values of `ir_embed`. Track P gap 1 adds `ir_embed::accepts`. Track P gap 3 adds `summary_check`. Track P gap 5 adds `places::inside_stated`. Track P gap 8 (L5) adds `eff_rows` (11), to 459. L5 part 2 adds `eff_sites` (23) and `eff_escape` (2), to 484. The moves into a `handle` (handlers that stop an abort) add `remove_moves` to `eff_embed`, to 485. Track P stage P4 part 3, third step, adds the group sets of `ir_embed` (a set of possible groups for each variable), to 504. Track P gap 8, W0504, adds the mode `fail` to `eff_embed` (`OpMode`, `resume_allowed`, `rejected_uses`, and the equality of modes), to 509. The sparse searches of `flows::reach_targets` (`search`, `kill_at`, `lemma_marks_grow`, `lemma_touch`; the release scale test) add 9, to 518. The wildcard places (`EmbedGroup::wild`, the binding group checks `spec_covers`, `spec_grow` and `spec_all_in`) change the count of `ir_embed`, to 515. Rule R-LATE adds `kont_late` (11) and `Continuation::exit_clause`, to 527. The translation validation of the borrowing mirror (`ir_refine`) adds 26, to 553. The translation validation of the effects mirror (`eff_refine`) adds 37, to 590. The checks of the nodes in no body (`eff_refine::eff_rest`, `eff_refine::flow_wf`, `ir_refine::ir_rest`) add 14, to 604. Track P, a closure value that holds more closure values (`EmbedInstr::JoinClo`, `cat_caps`), adds 2, to 606. The direct check of W0302, W0502 and W0503 on the facts (`eff_refine::moves_multi`, `none_mapped`, `eff_moves`) adds 4, to 610. The checks of the glue inputs (`glue`) add 35, to 645. The verified copies of the facts (`copies`) add 29, to 674. The tokens of the effects mirror (`eff_refine::tok_tables`, `tok_ok`, `find_use`, `find_copy`, `copy_point`, `any_multi`, `same_flag` and their loops) add 15, to 689. The W0301 search of the checker (`w0301_search`, 52) and the evidence of `flows::reach_targets` (`first_labels`, 6) add 58, to 747. The other values on the effects model (`eff_refine::lin_use_ok`, `find_touch`, `has_pair`, `lemma_held`, `on_model`, `eff_moves_rest` and their loops) add 11, to 758. The gen lists of the references into the same places, kept in the cache of the W0301 search (`keep_gens`, `lemma_gens_grow`), add 2, to 760. Plan stage F16 adds the instruction `Capture` to `eff_embed` (a clause gives its continuation to a value) and the spec `spec_k_use` (a `resume` or a `capture` uses the continuation) with its exec `has_k_use` to `eff_refine`; the count stays 760. The row form and the verdict (`ids` 47, `tables` 10, `verdict` 20) add 77, to 837. Track P, the load of a reference that a referent holds (`EmbedInstr::Load`), adds new cases only, so the count stays 837. Track P, the rules of signatures, calls and tasks (`sig_rules` 48, `task_modes` 18), adds 66, to 903. The look-ups by key of these rules (review of PR #268: `pair_index` 7, an index of the keys `(a, i)` by hash; `sig_rules` to 51, `task_modes` to 19) add 11, to 914. The check of the borrows through `Rc` handles (`ir_rc`: `rc_ok`, and `rc_moves_ok` for the moves of a handle) adds 23, to 937. Track P, the effect names and the input flags (`eff_names` 50; `tables` to 16 with `param_rooted`, `task_flags`, `RootKind` and `TaskKind`), add 56, to 993. Track P, the held reference of each load (`ir_held`), adds 17, to 1010. The sorted indexes (review of PR #272: `sorted` 31, a merge sort and a binary search; `eff_names` to 42, `verdict` to 11, `pair_index` to 2, with no index by hash left) bring the count to 1015. The caches of the W0301 search (`sorted` to 47 with the order of `Vec<usize>` and the growing index `Runs`; `w0301_search` to 48, with no hash and with no `same`) bring the count to 1025. The input facts of the places (`input_facts` 14: `place_facts` and `step_pairs`, which the bridge gives to the spec) bring the count to 1039. The homes of the mirror variables (`ir_held::mirror_homes`, with `spec_homes_of`; `ir_held` to 26) bring the count to 1048. The check of the stores of the IR (`ir_stores` 13: `stores_ok`, with `spec_stores_ok`) brings the count to 1061. A move of a borrowed `Rc` handle at a call with a reference to the handle itself (`ir_rc::cell_arg`, `cell_call`, the index of the owned variables in `rc_moves_ok`; `ir_rc` to 27) brings the count to 1065. Track P, a `resume` that passes up only what the handled body can do (`Sig::rups`; `eff_embed::rups_effects`, `quiet_body`, `rups_quiet`, and the `sig` argument of `eff_refine::abort_point` and `copy_point`), brings the count to 1073. Track P, the bindings right after a call (`ir_stores::call_touches`, `after_call` and its loop, with `spec_after_call`; `ir_stores` to 16), brings the count to 1076. Track P, a late binding of a copy (`ir_refine::fact_valid_at`: `quiet` allows a kill of a variable that is valid at the node in the facts, `spec_f_valid`; `ir_refine` to 35), brings the count to 1077. Track P, the abort rule of W0602 reads `unwound_at` (a value that a node ends with no move is not live across an abort there: `flows_linear::spec_abort_live` and `linear_violations`, and the abort premise of `eff_refine::spec_live_ok` and `spec_direct` with its exec `live_ok`), changes no count: 1077. Track P, kept slots and stop capabilities (`EffSig::kept`, `EffSig::stops`; `eff_embed::kept_abortable`, `abort_rule`, `is_stop`, `stops_only`, `inert` and their loops, and the stop rules of a call and a handle in `instr_ok`; `eff_refine::abort_point` and `aborts_first` read them), brings the count to 1088. Track P, near capabilities (`EffSig::near`: a once perform through the last capability of a near block needs no abort rule; `eff_embed::near_clauses` and its loop, with `v_near_clauses`, `v_near_cap` and `v_resume_first`, and the near rules of a call, a handle, a clause and `main` in `instr_ok`, `clauses_ok` and `eff_check`), brings the count to 1090. Track P, the variables of the stores through a reference (`ir_stores::change_roots`, `via_ok` and their loops, with `spec_via_ok`; `ir_stores` to 22), brings the count to 1096. Track P, the composition of the certificates (`cert` 10: `borrowing_cert` and `effects_cert`, which run all the checks of each certificate on a component, with `borrow_one`, `maps_fit` and `eff_cover_of`; item T12 of `docs/plan/trusted-base.md`), brings the count to 1106. The generated proof mutants (ADR 0020) showed that `eff_check` was proved sound only: a stricter check verified too. Now `eff_check` accepts exactly the mirrors that keep the rules (`r is Ok == spec_eff_ok`), with complete `instr_ok`, `node_ok`, `block_ok` and helpers (`lemma_post_some`, `lemma_rets_wf`), and `eff_refine::live_ok` and `scan` are complete too. This brings the count to 1108. Track P, the homes of the facts (trusted-base item T5: `ir_held::home_owned`, `homes_owned`, `named_pairs` and their loops, with `spec_homes_owned` and `spec_named_of`; `ir_held` to 32; `cert::borrowing_cert` runs them), brings the count to 1114. Trusted-base item T3, the records of the facts in the verified types (`TPlace` owns its steps and holds the whole record of a place, with `TPlace::is_wildcard` and `TPlace::is_one_place`; `THandler` owns its effect), adds 4, to 1118. ADR 0026, group 4 (a clause renews a moved value: `renews_at` in `moved` and `overwritten`; `flows::pair_in`, `flows::minus`, `flows_moves::spec_moved_closed` with `lemma_moved_gen`, `flows_linear::spec_overwrite_at`, and the gen lists of `eff_refine::tables` and `tok_tables`), brings the count to 1123. Trusted-base item T5, the exact homes (each version of a local has its owner row, so `cert::borrowing_cert` gives all the pairs to `mirror_homes`; `ir_held::named_pairs` and its loop, with `spec_named_of`, are removed; `ir_held` to 30), brings the count to 1121. Track P, tasks that give a value back (`EmbedInstr::InvokeRet`: `ir_embed::caps_of`, `anchor_cap_one` and `anchor_caps`, with `spec_anchor_caps`; B1rc refuses an `InvokeRet` through an `Rc` handle), adds 3, to 1124. Track P, wide closure values (`EmbedBody::wide`: a closure list that holds itself, or one family with other captures; `ir_embed::is_wide`, `cap_in`, `cap_sub` and `cap_list` with `spec_cap_sub`, in place of `caps_are`), brings the count to 1129.
The per-module counts below are from before the modules `tasks`, `window`,
`factgen`, `ir_wf`, `ir_cells`, `ir_temps` and `ir_embed`.

| Module | Verified |
| --- | --- |
| `places` | 27 |
| `dataflow` | 16 |
| `modes` | 9 |
| `lifecycle` | 16 |
| `tasks` | not recorded (see below) |
| `window` | not recorded (see below) |
| `task_conflict` | 12 (track P, W0405 against the task model) |
| `ir_refine` | 35 (track P, glue validation: `refines` decides `spec_refines`, the borrowing mirror has each edge, use and invalidation of the W0301 facts; `ir_rest` gives `spec_ir_rest`, no W0301 error at a node in no body; `weft_check::proof` calls them) |
| `ir_held` | 30 (track P, held references: `held_ok` decides `spec_held_ok`, the held reference of each load of the borrowing mirror is the value of the last store into the cell of the root of its source on each path; `mirror_homes` decides the homes of the mirror; `homes_owned` decides `spec_homes_owned`, the home of each variable of the facts is the root of its owner in the facts; `cert::borrowing_cert` calls them) |
| `ir_stores` | 22 (track P, the stores of the IR: `stores_ok` decides `spec_stores_ok`, each store of the IR into a root that a load reads is at a node that binds a variable with that home or that can change the root, and each such binding has a store or comes right after calls that can change the root; `via_ok` decides `spec_via_ok`, the variable of each store through a reference has each root that the facts change at its node; `weft_check::proof` calls them) |
| `eff_refine` | 73 (track P, effects glue validation: `eff_refines` decides `spec_eff_refines`, the effects mirror holds the linear values, the tokens (affine values and `once` values) and the continuation state of the facts mirror `FlowFacts`; `eff_rest` gives `spec_eff_rest`, no effects error at a node in no body; `eff_moves` decides `spec_eff_moves`, no W0302, W0501, W0502 or W0503 on the facts at a node of the body; `eff_moves_rest` decides `spec_eff_moves_rest`, the same for the pairs that the model does not decide; `flow_wf` decides `spec_flow_wf`; `weft_check::proof` calls them) |
| `glue` | 35 (track P, the glue inputs: `gens_exact`, `ir_cover`, `eff_cover`, `ir_same_verdict`, `eff_same_verdict`; `weft_check::proof` calls them) |
| `cert` | 10 (track P, item T12: `borrowing_cert` and `effects_cert` run each check of the borrowing and the effects certificate on one component, from the rows, the gen sets, the mirrors and the maps of the glue; their postconditions `spec_borrowing_cert_ok` and `spec_effects_cert_ok` give the hypotheses of the glue theorems for each body with the verdict `Proved`; `weft_check::proof` calls them) |
| `copies` | 29 (track P, the fact copies: `w_facts`, `flow_facts`, `fact_graph` and `body_map` make the flat forms `WFacts`, `FlowFacts`, `FactGraph` and `Refinement` from the row form `FactRows` of the facts, with postconditions that say that each row is in the copy and that the copy has nothing else; `lemma_rows_error`; the checker and `weft_check::proof` call them) |
| `ir_rc` | 27 (track P, B1rc: `rc_ok` gives `spec_rc_ok`, the conditions of B1rc on a borrowing mirror and its side table `EmbedRc` of the `Rc` handles; `rc_moves_ok` gives `spec_rc_moves_ok` on the mirror and the rows of the facts: no node of the body moves a handle that the body borrows through, except a `Call` of the mirror with a mutable argument that is a reference to the handle itself (`spec_cell_call`); `weft_check::proof` calls them) |
| `w0301_search` | 48 (track P, the W0301 search: `errors` decides `error(R, P)` of the spec on the row form `FactRows`, with the exact postcondition `spec_hit == copies::spec_rows_error`; the hints of the caller (the ranks, the region of a reference) change only the work; the two caches find a list in a growing sorted index (`sorted::Runs`, `find_row`); `weft_check::rules::invalidation` calls it) |
| `ids` | 47 (track P, the row form: the id types of the facts and the trait `Id`; `rows2`, `rows1`, `rows3`, `ids2`, `ids1` copy between typed relations and rows with exact postconditions; `weft-facts`, `weft_check::flows` and `weft_check::rules` call them) |
| `tables` | 16 (track P, the row form: `fact_rows` makes `copies::FactRows` from the typed tables of `FnFacts` (`spec_rows_of`); `is_wild_step`, `is_one_step`; `FnFacts::rows` calls it; the input flags `param_rooted` and `task_flags` with exact postconditions, `weft_check::rules` calls them) |
| `eff_names` | 42 (track P, the effect names: `names_of` sorts the names once and gives each name a number, two numbers are equal exactly when the names are equal; `effect_rules` gives W0702, W0705, W0805, W0803, W0801 and W0802 with the exact postcondition `s_hits_exact`; `weft_check::rules` calls it) |
| `verdict` | 11 (track P, the verdict: `error_ids` gives the typed W0301 errors of the hits of `w0301_search::errors`; `uncovered` gives exactly the violations that no error diagnostic holds (`spec_uncovered`), with a sorted index of the keys (`has_key_sorted`); `weft_check::rules::invalidation` and the driver call them) |
| `pair_index` | 2 (track P, review of PRs #268 and #272: `pair_index` is a sorted index of the keys `(a, i)` and `has_pair` gives exactly the membership of a key (`spec_has_pair`); `sig_rules` and `task_modes` use it for the look-ups by key) |
| `sorted` | 47 (track P, review of PR #272: the sorted indexes; the trait `SortKey` (a total preorder), `sort_index` (a merge sort of the positions, `s_sort_index`), `lower_bound` and `find` (a binary search, exactly `s_has_same`), the order of the bytes `s_lex`; the order of the lists of numbers `s_lexw`; the growing index `Runs` (sorted runs like a binary counter: `runs_add`, `runs_find`, `s_runs`); `eff_names`, `pair_index`, `verdict` and `w0301_search` use them, so the cost of a look-up does not depend on hashes) |
| `input_facts` | 14 (track P, the input facts of the places that the bridge gives to the spec: `place_facts` (`unstable`, `wildcard`, `one_place`, `param_rooted`; `s_place_facts`) and `step_pairs` (exactly `step_alias` and `step_within`; `s_step_pairs`), with a sorted index by depth, root and class of the last step; `weft_check::bridge::each_fact` calls them) |
| `sig_rules` | 51 (track P, the rules of signatures and calls: `mutation_rules` (W0402, W0703), `alias_conflict` (W0312), `arg_outside` (W0203), `ref_outside` (W0204, W0605) and `not_uniq` (W0406) give exactly the relations of the spec; `s_pointwise`, `s_within` and `s_inside_stated` are the Datalog rules, and `lemma_within` and `lemma_inside` give the tests on the steps; `weft_check::rules` calls them) |
| `task_modes` | 19 (track P, the task rules: `fork_captures` (W0401, W0403) and `stealable` (`stealable(T) :- task(T), !pinned(T)`, with `pinned` as the least relation of its rules, `lemma_pinned`) give exactly the relations of the spec; `weft_check::rules::tasks` calls them) |
| `eff_embed` | 47 (track P stage L4; 41 before the moves into a `handle`, 42 before the mode `fail`: `resume_allowed` and `rejected_uses` decide W0504, the type pass calls `rejected_uses`) |
| `eff_rows` | 11 (track P gap 8, L5: the row checks of W0702, W0805 and W0803 with exact postconditions; `eff_names::effect_rules` calls `row_outside` and `started_check` on the numbers of the effect names) |
| `eff_sites` | 23 (L5 part 2: the decision core of the facts of the row checks with exact postconditions: `resolve_chain` and `made_site_core` for `weft_sema::factgen::frames::resolve_all` and `made_site_dests`, `pass_ops` for the walk of `call_row_ops`, `kept_clauses` for `analysis::clause::call_op_clauses`) |
| `eff_escape` | 2 (L5 part 2: `first_escape`, the decision of W0313 for a capability; `weft_sema::analysis::clause` calls it) |
| `w0301` | in the total (see below) |
| `flows` | 39 (24 before the sparse searches of `reach_targets`, 33 before the evidence `first_labels`) |
| `flows_linear` | 9 |
| `flows_multi` | 21 |
| `flows_moves` | 7 |
| `summary_check` | 6 (the summary check of a body, gap 3: `summary_gaps` is `None` exactly when `spec_summary_covers`; `weft_sema::analysis::callgraph::infer` calls it) |
| `factgen` | not recorded; part 2 of P2 added 8 (`empty`, `bind`, `end`, `lemma_end_frees`, `call_main`, `lemma_any_inv_concat`, `lemma_call_kills`, and the new fields of `Frag::extend`) |

The modules `flows`, `flows_linear`, `flows_multi` and `flows_moves` are
from track P stage P7a (gap 7). With them, and with the other modules since
the count above (P2 part 2 included), the crate gives `268 verified, 0 errors` (2026-12-04). With `task_conflict` and `w0301` (track P gap 6) it gives `373 verified, 0 errors`. With the closure values of `ir_embed` (track P stage P8) it gives `392 verified, 0 errors`. With `ir_embed::accepts` (track P gap 1) it gives `400 verified, 0 errors`. With `eff_embed` (track P stage L4, 41) it gives `441 verified, 0 errors`. With `summary_check` (track P gap 3) it gives `447 verified, 0 errors`. With the group sets of `ir_embed` (track P stage P4 part 3, third step) it gives `504 verified, 0 errors` with all modules. With the sparse searches of `flows::reach_targets` it gives `513 verified, 0 errors`.

To verify one module, add `--verify-module <name>`.

To test and lint the compiled code, run:

```bash
cargo test -p weft-verified
cargo clippy -p weft-verified --all-targets -- -D warnings
```

The proofs do not use `assume`, `admit`, `external_body`, or new axioms. Each
loop has a `decreases` clause. Thus each exec function terminates.

## `places`: the place algebra

A place is a root and a sequence of steps. Each exec function returns exactly
the value of its spec function.

| Exec function | Ensures |
| --- | --- |
| `step_alias` | `r == spec_step_alias(*a, *b)` |
| `step_within` | `r == spec_step_within(*a, *b)` |
| `step_class` | `r == spec_step_class(*s)` |
| `may_prefix` | `r == spec_may_prefix(m@, p@)` |
| `crosses_unstable` | `r == spec_crosses_unstable(from as int, p@)` |
| `invalidates` | `r == spec_invalidates(m@, p@)` (rule 3) |
| `within` | `r == spec_within(p@, d@)` |
| `overlaps` | `r == spec_overlaps(p@, q@)` |
| `inside_stated` | `r == spec_inside_stated(a@, d@, wild, opt_steps(base))`: the stated place of a result (`Ctx::inside_stated`) |
| `concat` | `r@ == a@ + b@` (not yet used; sema substitutes signature places with its own code) |

| Lemma | Statement |
| --- | --- |
| `lemma_step_alias_symmetric` | Step aliasing is symmetric. |
| `lemma_step_class` | Steps of different classes do not alias, and neither is within the other. The bridge compares only the steps of one class. |
| `lemma_no_self_invalidation` | Rule 4: a mutation of `p` does not invalidate a reference to `p`. |
| `lemma_stable_suffix_survives` | Rule 4: if all steps of `p` after `m` are stable, a mutation of `m` does not invalidate `p`. |
| `lemma_disjoint_no_invalidation` | A mutation does not invalidate a place that it does not overlap. |
| `lemma_deeper_mutation_weaker` | A mutation of `m + s` invalidates only places that a mutation of `m` invalidates. This makes the wildcard `mut(w..)` sound. |
| `lemma_step_within_alias` | Step inclusion gives step aliasing. |
| `lemma_within_overlaps` | If `p` is in `d`, then `d` can be a prefix of `p`. |
| `lemma_cover_invalidates_more` | Signature soundness: if `m` is in the declared place `d`, then `d` invalidates each place that `m` invalidates. |
| `lemma_within_transitive` | Inclusion is transitive. |
| `lemma_split_sides_disjoint` | The two sides of one split do not overlap. |

## `dataflow`: gen/kill propagation

`propagate` computes the least set that is closed under the two gen/kill rules.
The checker analyses use it. The theorem is the postcondition:

```text
forall i. out[i] == spec_in_lfp(spec_view(succ), gen@, kill@, i)
```

Node `i` is marked if and only if each closed set contains `i`.

The proof has three parts:

1. Soundness. Each marked node is in each closed set. `lemma_step_sound` shows
   one marking step. The loop invariant `spec_work_inv` keeps the property.
2. Completeness. At the end, the marked set is closed (`lemma_marked_closed`).
   Thus the least fixpoint is in the marked set (`lemma_done`).
3. Termination. The measure `2 * spec_count_unmarked(out) + work.len()`
   decreases on each worklist iteration (`lemma_count_unmarked_mark`).

| Lemma | Statement |
| --- | --- |
| `lemma_step_sound` | A successor of a `gen` node, or of a non-`kill` node in the least fixpoint, is in the least fixpoint. |
| `lemma_marked_closed` | If the successors of each `gen` node and of each marked non-`kill` node are marked, the marked set is closed. |
| `lemma_done` | When the worklist is empty, the marked nodes are exactly the least fixpoint. |
| `lemma_mark_and_push` | To mark a node of the least fixpoint and push it keeps the invariant. It removes one unmarked node. |
| `lemma_pop` | To pop a node keeps the invariant. The popped node becomes the active node. |
| `lemma_count_unmarked_mark` | To mark an unmarked node decreases the unmarked count by 1. |
| `lemma_marked_contains` | A node is in `spec_marked(out)` if and only if `out` marks it. |
| `lemma_push_contains` | A push keeps each element and adds the pushed element. |
| `lemma_pop_contains` | A pop removes only the last element. |

Note: in this Verus version, `Set<int>` contains only finite sets. The least
fixpoint is a subset of the nodes, so it is finite. The theorem is the same.

## `modes`: the mode lattice

The facts have a flag for each axis of a variable (`nonportable`, `uniq`, `once`).
`weft-facts` makes a `Modes` value from them (`VarInfo::capture_mode`, `uniqueness`).
The checker decided W0406 (`not_uniq`), W0403, W0401 and `pinned` with `submode`
and `join` until track P moved these rules into `sig_rules` and `task_modes`, which
read the flags of the facts as the spec does. Sema joins the uniqueness of two values, of the states of
branches and of the captures of a closure with `join` (`weft_facts::join_uniq`),
and finds the pinned tasks of a body with `submode`. W0503 and W0402 use flags of
the facts (`once_var`, `shared_root`).

| Exec function | Ensures |
| --- | --- |
| `bottom` | `r == spec_bottom()` |
| `submode` | `r == spec_submode(*a, *b)` |
| `join` | `r == spec_join(*a, *b)` |

| Lemma | Statement |
| --- | --- |
| `lemma_submode_reflexive` | Submoding is reflexive. |
| `lemma_submode_transitive` | Submoding is transitive. |
| `lemma_submode_antisymmetric` | Submoding is antisymmetric. Thus it is a partial order. |
| `lemma_join_is_lub` | The join is the least upper bound. |
| `lemma_bottom_crosses` | Plain immutable data can go to each mode (mode crossing). |

## `lifecycle`: continuations and linear values

The interpreter uses these state machines at run time.

`Continuation` and `Linear` are not `Copy` and not `Clone`, and they are
`non_exhaustive`: code outside this crate makes a record only with `new` or
`fork_multi`.

| Exec function | Ensures |
| --- | --- |
| `Continuation::new` | The state is `Fresh`. |
| `Continuation::resume` | The resume succeeds only if the state is `Fresh`, or `Resumed` for a `multi` continuation. A second resume of a `once` continuation fails with `AlreadyResumed`. A resume after a drop fails with `AlreadyDropped`. A failure does not change the state. |
| `Continuation::drop_now` | The drop aborts only a `Fresh` continuation. Otherwise it does not change the state. The mode does not change. |
| `Continuation::exit_clause` | The exit of a clause frame: `drop_now`, then `end` if the drop does not abort. It aborts exactly for a `Fresh` record, and the state is `Dropped` after it. The interpreter makes the same two calls at a clause return and at an unwind of a clause frame. |
| `Continuation::fork_multi` | The new record is equal to the original (state and mode). The original does not change. |
| `Linear::new` | The state is `Live`. The record keeps the `on abort` flag of the type. |
| `Linear::consume` | The consume succeeds only for a `Live` value. A failure (`NotLive`) does not change the record. |
| `Linear::consume_or_fault` | As `consume`. A failure is `Twice` for a `Consumed` value and `AfterAbort` for an `Aborted` value, and it does not change the record. |
| `Linear::unwind` | `Ok(true)`: `on abort` runs, only for a `Live` value with `on abort`. `Ok(false)`: the value is finished. `Err(NoOnAbort)`: a `Live` value with no `on abort`. Only `Ok(true)` changes the record. |
| `Linear::is_finished` | `r == (state != Live)` |

| Lemma | Statement |
| --- | --- |
| `lemma_finish_once` | A finished value is `Consumed` or `Aborted`. |

Together, these specs show that a `once` continuation resumes at most one time.
They also show that a linear value finishes (consume or abort) at most one time.

## `tasks`: the how of a task slot

Plan stage R0z Z9c-A (proof P1). The fact generator joins what it knows about
a task of a call slot: the flags `thread`, `twice`, `many`, `seq` and
`foreign`, the values of the interface that run at the same time (`with`), and
the places that the callee changes and reads while the task runs. Sema uses
`compose` to add the values of the interface that run with a task of a call
slot outside its window (`analysis::tasks::add_with`).

| Exec function | Ensures |
| --- | --- |
| `union` | `spec_union(a@, b@, r@)`: an entry is in `r` if and only if it is in `a` or in `b` (also for sets that are not sorted). For two sorted sets, `r` is sorted (strictly increasing, so no duplicates). |
| `compose` | `spec_composed(a, b, &r)`: each flag of `r` is the `or` of the flags, and each set is the union of the sets. For sorted hows, `r` is sorted. `spec_le(a, &r)` and `spec_le(b, &r)`: no flag and no entry of `a` or `b` is lost. |

| Lemma | Statement |
| --- | --- |
| `lemma_has_next` | An entry of the first `n + 1` entries is an entry of the first `n` entries or entry `n`. |
| `lemma_has_push` | The entries of `s.push(v)` are the entries of `s` and `v`. |
| `lemma_compose_monotone` | The composition is monotone: hows within hows give a composition within the composition. |
| `lemma_compose_empty` | The composition with the empty how keeps the how. |

The proof does not show that the inputs are complete (that the fact generator
gives each value that can run with the task). The fact oracle tests that (the
`with` check, `docs/ir.md` 8.5). The stage that added this module had no Verus
in its build container: the module was not verified there, and the count of
the module is not recorded. Run `verus` (above) to verify it.

## `window`: the window of a late slot

Plan stage R0z Z9c-B (proof P2). A late slot of a call has four task nodes
(the start `s`, the second start `d`, the node `x` of the code that runs with
the task, the end `e`). The task is active in the least fixpoint of the
`dataflow` rules with `gen = {s}` and `kill = {e}`
(`dataflow::propagate`).

| Lemma | Statement |
| --- | --- |
| `lemma_within_closed` | The least fixpoint is inside each closed set. |
| `lemma_slot_window_sound` | With the edges `s -> d -> x -> e`, `s` a `gen` node and `d`, `x` not `kill` nodes, the window has `d`, `x` and `e` (also with more `gen` nodes). |
| `lemma_slot_window_exact` | With `s` the only `gen` node, `e` a `kill` node and no successor of `s`, `d` or `x` outside the slot, the window is in `{d, x, e}`. |
| `lemma_slot_window_local` | With `local_code` (the predecessors `pre` of `Main` are `gen` nodes too), the window is in `pre`, the abort paths `out` of `Main`, and `Main`, `s`, `d`, `x`, `e`, if that set is closed (change C8 of the design review). |

The lemmas do not show that the fact generator builds such a graph
(`NodeTable::late_slot_nodes`); the tests and the oracles check that. The stage
that added this module had no Verus in its build container: the module was not
verified there.

## `task_conflict`: W0405 for one task

Track P (W0405 against the task model). `rules.rs::tasks` calls
`task_conflicts` for each task. It computes `active` with `dataflow::propagate`
(`gen`: the `spawned_at` nodes, `kill`: the `joined_at` nodes), and then
`node_conflict` at each active node. The search order is the order of the
checker before this module, so the diagnostics do not change. The places are
of any type; the checker gives `Ctx::overlaps` and `kept` as functions.

| Function | Postcondition |
| --- | --- |
| `node_conflict` | The result is `Some` if and only if `spec_node_conflict` holds: a task write overlaps a read or a mutation of the node, a task read overlaps a mutation, a lent place overlaps a task place, or a free that the task does not keep overlaps a task place. |
| `task_conflicts` | The result at node `i` is `Some` if and only if `i` is in the least fixpoint of `active` and `spec_node_conflict` holds at `i`. |

`proofs/link/src/tasks_link.rs` links the result to the access rule `w0405` of
the task model (`proofs/borrowing/src/tasks_cfg.rs`).
## `flows`, `flows_linear`, `flows_multi`, `flows_moves`: the flow analyses

These modules are the checker analyses of W0302, W0304, W0501, W0502, W0503,
W0601, W0602 and W0604 (track P stage P7a, gap 7). The checker calls them
(`crates/weft-check/src/flows.rs`). Before this stage, only the agreement
tests with the Datalog spec checked these analyses.

The input is the facts mirror `FlowFacts` (`flows.rs`): the facts of one
function, with an index for each id. A binary relation is a list of pairs,
in the order of the spec arguments (`spec_has(r, a, b)`). A unary relation is
a list of flags (`spec_flag(s, i)`). Each spec relation of `spec/weft.dl` is
a Verus spec over the mirror. A recursive relation is the least set that is
closed under its rules, for one variable, as in `dataflow`. The precondition
`spec_flow_wf` says that each index is in range.

| Exec function | Ensures (for all `v`, `p`) |
| --- | --- |
| `flows_moves::moves_violations` | `spec_has(r.use_after_move@, v, p) == spec_use_after_move(f, v, p)`; the same for `use_before_set` and `moved_immovable` |
| `flows_linear::linear_violations` | `spec_has(r.unconsumed@, v, p) == spec_unconsumed(f, v, p)`; the same for `overwritten` and `abort_unhandled` |
| `flows_multi::multi_violations` | `spec_has(r@, v, p) == spec_live_across_multi(f, v, p)` |

The spec relations:

| Spec relation | Spec function |
| --- | --- |
| `moved`, `unset` | `spec_moved`, `spec_unset` (both `spec_flow_from`) |
| `use_after_move`, `use_before_set`, `moved_immovable` | `spec_use_after_move`, `spec_use_before_set`, `spec_moved_immovable` |
| `ends_linear`, `live_linear` | `spec_ends_linear`, `spec_live_linear` |
| `unconsumed`, `overwritten`, `abort_unhandled` | `spec_unconsumed`, `spec_overwritten`, `spec_abort_unhandled` (`spec_abort_live` or `spec_abort_task`) |
| `multi_at`, `once_var` | `spec_multi_at`, `spec_once_var` |
| `live_in`, `live_out` | `spec_live_in`, `spec_live_out` (the least pair of sets, `spec_live_closed`) |
| `live_across_multi` | `spec_live_across_multi` (`spec_lam_once`, `spec_lam_ref` or `spec_lam_arg`) |

The proofs relate each spec relation to `spec_in_lfp` of `dataflow` with gen
and kill flags of one variable (`lemma_live_linear`, `lemma_live_out`,
`lemma_flow`): the two relations have the same closed sets. `reach_targets`
(`flows.rs`) gives the fixpoint at the uses of a variable with two
propagations in the region of the uses (`lemma_region`). Each propagation is
a `search`: a work list that starts from a list of seeds and looks only at
the nodes that it marks. The flags of the kill nodes, the targets and the two
searches are in a work space that each call clears again, so a variable
costs as much as its region, not as much as the function. The region has only
nodes with a rank of the least rank of a gen node or more. The ranks come
from the checker (the strongly connected components); `check_monotone`
checks that no edge goes to a lower rank before the ranks count. Else all
ranks are 0. The proof of
`lemma_region` uses closed sets, not paths.

Two readings of the spec are in the mirror, not in the proofs:

- `prefix(Rt, Path)` is `spec_prefix`: the same root and `spec_may_prefix`
  of `places`. The checker uses the same reading for each place comparison.
  No proof says that it is the Datalog relation `prefix` of the place facts.
- `call_arg(P, A, I)` has no `I` in the mirror. No rule here reads it.

The code that makes the mirror from `FnFacts` (`weft-check/src/flows.rs`) is
not verified.

## `kont_late`: rule R-LATE

`late_quiet` decides rule R-LATE of `weft_sema::factgen::late` on a mirror of a clause
body (the quiet flag and the successors of each block): each block on each path from the
block of the make of a closure that captures the continuation has a quiet terminator.
Postcondition: a true result gives `spec_late_ok` (the soundness direction; a false result
keeps the body out of the proofs). `proofs/link/src/late_link.rs` uses it.

## `w0301`: the gen sets of W0301

Track P, gap 6. The checker (`crates/weft-check/src/rules.rs`) takes the gen
nodes of W0301 from this module. Before, only the agreement with the Datalog
spec tested this glue.

The input is a mirror of the facts of one function (`WFacts`): the places (a
root, the parent, the steps and the flags `wildcard` and `one_place`) and the
input relations that `invalidated_at` reads (`points_into`, `mutates_at`,
`performs_at`, `footprint`, `lends_mut`, `writes_via`, `owner`, `moved_at`,
`scope_end`, `unwound_at`, `releases_at`, `moved_part`). The spec functions
copy the rules of `spec/weft.dl`: `s_alias`, `s_prefix`, `s_strict_prefix`,
`s_crosses_unstable`, `s_in_one`, `s_same_one`, `s_wild_at`, `s_overlaps`,
`s_part_moved_at`, `s_frees_at`, `s_mutates_at` (with the footprint rule),
and one function for each of the nine rules of `invalidated_at` (`s_rule1` to
`s_rule9`, and `s_invalidated_at`). A recursive relation is a recursive spec
function on the parent. On well formed facts (`s_wf`: the parent has a lower
index, the same root and the steps without the last one; one root place for
each root; the indices are in range) the recursion ends, so the function is
the least fixpoint of the rules.

| Exec function | Ensures |
| --- | --- |
| `check_wf` | `r == s_wf(*w)` |
| `W0301::new` | `Some` exactly when `s_wf(facts)`; then `inv()`: the outermost wildcard base and the one-place wildcard place of each place, the mutations (sorted, with the footprint rule), the lends, the frees with their causes and the changers of each root are exact for the spec relations |
| `W0301::prefix`, `strict_prefix`, `same_one`, `overlaps` | `r ==` the spec relation (`s_prefix`, ..., `s_overlaps`) |
| `W0301::mutation_kills` | `r == s_mut_kills`: the bodies of rules 1, 4 and 6 (and 7, 8, 9) |
| `W0301::free_kills` | the free rules 2, 3 and 5 for one free entry |
| `W0301::witness`, `witnesses_at`, `witnesses` | a witness for exactly the nodes that can invalidate a reference into `ps`; its flag `mutation` is exact for rules 1, 4, 6, and its flag `other` is exact for rules 2, 3, 5, 7, 8, 9 (`witness_ok`) |
| `W0301::candidates` | the union of the changers of the roots of `ps`, sorted |
| `counts` | the gen decision of one witness with or without `writes_via` |

| Lemma | Statement |
| --- | --- |
| `lemma_alias`, `lemma_prefix`, `lemma_strict_prefix`, `lemma_crosses`, `lemma_rule3` | The place relations of the spec are the step relations of `places` with the same root. |
| `lemma_wild`, `lemma_outer`, `lemma_in_one`, `lemma_same_one` | `wild_at` and `same_one` through the outermost wildcard base and the outermost one-place wildcard place. |
| `lemma_overlaps` | `overlaps(P, Q)`: inside one one-place wildcard place the steps decide, else the steps of the outermost bases decide. |
| `lemma_wild_path`, `lemma_wild_change` | The rules with an existential wildcard base `B` need only the outermost base. |
| `lemma_gen_exact` | `invalidated_at(R, P)` is `s_gen`: a mutation hit without `writes_via(P, R)`, a lend hit or a free hit. |
| `thm_gen_set` | The gen set is exact: `invalidated_at(R, n)` holds if and only if `witnesses` gives a witness of `n` that `counts` with `via = writes_via(n, R)`. |

`proofs/link/src/w0301_link.rs` proves that on the facts of a B1 CFG
`s_invalidated_at` is the `invalidated_at` that the L2 theorems assume.

## `w0301_search`: the W0301 decision of the checker

Track P, "The W0301 search as built" (`docs/plan/core-ir.md` 6). The checker
(`rules::invalidation`) reports `error(R, P)` of `spec/weft.dl` from this
module. Before, the checker had its own search, and only the agreement tests
compared it with the spec.

| Exec function | Ensures |
| --- | --- |
| `errors` | `Some(o)`: `spec_hit(o.hits, v, n) == copies::spec_rows_error(r, s.facts, v, n)` for each `v` and `n`. `None` only if an index of `cfg_edge`, `uses` or `rebound_at` is out of range, or the counts of `r` and `s` differ. |
| `closed_back` | `ok`: the list of the caller holds each node of the region of the uses (`flows::spec_region` with no ranks) |
| `gen_list` | the gen nodes of the witnesses with the `writes_via` flags (`glue::spec_counts`) |
| `changes`, `changers_in` | each node of the list that changes a root of the places of the reference is kept |
| `var_reach` | the result at each use is `spec_in_lfp` of the gen nodes and the kill nodes (`flows::reach_targets`, or the shared search of the whole graph) |
| `var_hits` | the hits of one reference are its errors on the rows |
| `keep_gens` | the cache keeps the gen nodes of an entry, with their gen set and a floor of their ranks (`spec_gens_ok`) |

| Lemma | Statement |
| --- | --- |
| `lemma_rows_lfp` | The error on the rows is a use and `spec_in_lfp` on the graph of the rows. |
| `lemma_restrict` | Gen nodes that hold each gen node of the region give the same result at each use (from `flows::lemma_region`). |
| `lemma_kill_free` | Kill nodes outside the fixpoint with no kill node change nothing. |
| `lemma_rank_floor` | A gen node reaches only nodes of its rank or higher. |
| `lemma_gen_at`, `lemma_gen_all` | The witnesses of a list of nodes (of all nodes) give `invalidated_at` at the nodes of the list (at all nodes). |

The references into the same places with no `writes_via` have the same gen
nodes. The cache keeps them once for each entry (`spec_gen_entry`: the gen set
of `Sets` that has them, a floor of their ranks, and the gen nodes of the
witnesses of the entry). Thus each such reference does not read the witnesses
again (`WSearch::gens`, `tests/scale.rs`
`references_into_one_place_share_their_gen_list`).

The hints of the caller change only the work: the ranks count only if
`check_monotone` holds, and a region counts only if `closed_back` holds. The
evidence (`WHit::first`, from `flows::first_labels` and `whole_labels`) has no
specification. `proofs/link/src/search_link.rs` joins `errors` to the
certificate theorems.

## `ir_refine`: translation validation of the borrowing mirror

The glue `weft_sema::factgen::embed` makes the mirror of each body that
`ir_embed` checks. `ir_refine` checks the mirror against the W0301 facts of the
component (`FactGraph`: the successors, `rebound_at`, `uses` and the gen sets
of the checker), under a map of the nodes and the variables (`Refinement`).

| Exec function | Ensures |
| --- | --- |
| `refines` | `r ==> spec_refines(*f, *b, *r)`: each edge of the facts in the body is a path of the mirror through nodes that kill no mapped variable; each use and invalidation of the facts is in the mirror; the mirror kills a variable only where the facts kill each variable that maps to it; a variable with no mirror variable has no `gen` fact or no use in the body; an edge into the body from outside comes from an inert node |
| `ir_rest` | `r ==> spec_ir_rest(*f, cover@)`: at each node with no `cover` flag (a node in no body), no use of a variable is in the least fixpoint of `invalid` (computed with `propagate`), so no W0301 error is there |

`proofs/link` (`refine_link.rs`, `thm_refines_sound`) proves that `spec_refines`
and `ir_embed::spec_accepts` give no W0301 error (`spec_f_error`) on the facts
at a node of the body. `weft_check::proof` calls `refines` on each mirror.

## `ir_held`: the held reference of each load

A load of the borrowing mirror (`EmbedInstr::Load { dst, src, held }`) copies
`held`: the glue selects the variable that stands for the reference in the
slot. `ir_held` checks this selection on the mirror, with the home of each
variable (the root whose storage holds its value; `Mirrored::homes`).
`mirror_homes` decides these homes from the home of each variable of the
facts (the glue `homes_of`). `homes_owned` checks that home against the
owner rows of the facts (trusted-base item T5).

| Exec function | Ensures |
| --- | --- |
| `mirror_homes` | `r is Some ==> spec_homes_of(*b, pairs@, r->0@)` and `r is None <==> !spec_pairs_agree(*b, pairs@)`: the pairs give the mirror variable and the home of each variable of the facts. A mirror variable that a pair names has the home of its pairs (they must agree). Each other mirror variable has the root `x` exactly when it is a parameter, a load has it as the held reference, and the source of each such load has groups with the one root `x` (`spec_fresh_root`); else no home |
| `homes_owned` | `r == spec_homes_owned(*rows, vars@, pairs@)`: one variable of the facts for each pair, and the home of each pair is `Some(x)` exactly when a row `owner(q, v)` of its variable `v` has a place `q` with the root `x` (`spec_home_owned`, `spec_owned`). So a variable that the facts own has its one owner root, and a variable with no owner row has no home |
| `home_owned` | `r == spec_home_owned(*rows, v, h)`, for one variable of the facts |
| `held_ok` | `r ==> spec_held_ok(*b, homes@)`: for each load, each group of `src` has one root `x`, `held` has the home `x`, and the load is not in the least fixpoint (computed with `propagate`) of "a different value can be in the cell of `x`": the start (unless `held` is a parameter with the home `x`), a binding or a kill of another variable with the home `x`, or a node that can change the storage of `x` (a mutable argument or captured reference with a group of root `x`, a `Write` through one, an `Alloc` or a `Free` of `x`); a binding of `held` ends it |

`proofs/link` (`held_link.rs`, `thm_held_slot_trace`) proves that with
`spec_held_ok`, each run in which a load reads the cell of its root is a run of
the B1 CFG of the mirror. `weft_check::proof` calls `held_ok` on each mirror
after `refines`. Before `held_ok`, `cert::borrowing_cert` calls
`homes_owned`, and it computes the homes with `mirror_homes` from all the
pairs: a pair with no home is a claim too (`homes_link.rs`,
`thm_homes_owned`).

## `ir_stores`: the stores of the IR against the homes

The glue `weft_sema::factgen::stores` lists the stores of the IR at the nodes
of a borrowing mirror (`to_verified`): each store has its node and where it
writes (`StoreRoot::Root(x)`: the storage of root `x`; `StoreRoot::Via(v)`:
through the reference in mirror variable `v`, so a root of a group of `v`;
`StoreRoot::Any`: each root). `ir_stores` checks the list against the mirror
and its homes, for the roots that a load reads (`spec_load_root`).

| Exec function | Ensures |
| --- | --- |
| `stores_ok` | `r == spec_stores_ok(*b, homes@, stores@)`: each store is at a node of the mirror; for each root `x` that a load reads, each store that can hit `x` is at a node that binds a variable with the home `x` or that can change the storage of `x` (`spec_touches`); and each node that binds a variable whose home is a root that a load reads has a store that hits that root, or comes right after calls that can change that root (`spec_after_call`) |
| `via_ok` | `r == spec_via_ok(*b, *rows, *map, stores@)`: each place of `mutates_at` in the rows is a place of the facts; each store through a variable (`StoreRoot::Via(v)`) is at a node of the mirror, and `v` has a group of each root that the facts change at a node of the facts that the map of the body gives that mirror node (`spec_facts_change`) |

`proofs/link` (`stores_link.rs`, `thm_ir_trace_slot_trace`) proves that with
`spec_stores_ok`, each run in which the cells change only at the stores of the
IR is a slot trace of `held_link`. `weft_check::proof` calls `stores_ok` on each
mirror after `held_ok`.

The glue chooses the variable of a store through a reference. `via_ok` checks
that choice against the facts: `thm_fact_trace_ir_trace` of `stores_link.rs`
proves that with `spec_via_ok`, each run in which a store through a reference
changes only the roots that the facts change at its node is such a run of the
IR. `weft_check::proof` calls `via_ok` after `stores_ok`.

## `eff_refine`: translation validation of the effects mirror

The glue `weft_sema::factgen::eff_embed` makes the mirror of each body that
`eff_embed` checks. `eff_refine` checks the mirror against the facts mirror of
the flow analyses (`FlowFacts`, on which the checker computes W0601, W0602 and
W0501), under a map (`EffRefinement`): the chain of mirror nodes of each node
of the body, the slot of each linear variable in each frame, and the
continuations.

| Exec function | Ensures |
| --- | --- |
| `flow_wf` | `ok == spec_flow_wf(f)`: each index of the facts mirror is in range |
| `moves_multi` | `spec_moves_multi(f, &m)` (requires `spec_flow_wf(f)`): `m` has exactly the pairs of `use_after_move` and `live_across_multi` (with `moves_violations` and `multi_violations`) |
| `eff_rest` | `res ==> spec_eff_rest(f, cover@)` (requires `spec_flow_wf(f)` and `spec_moves_multi(f, m)`): at each node with no `cover` flag (a node in no body), no `unconsumed`, `overwritten`, `abort_unhandled`, `use_after_move` or `live_across_multi` (with `linear_violations` and the pairs of `m`) |
| `eff_moves` | `ok == spec_eff_moves(f, *r)` (requires `spec_moves_multi(f, m)`): at each node of the body (each node that `r` maps), no `use_after_move` (W0302, W0501, W0502) and no `live_across_multi` (W0503). The tokens of the mirror give these codes on the model only for the variables with a token, so the certificate decides the other pairs on the facts with `eff_moves_rest` |
| `eff_moves_rest` | `ok ==> spec_eff_moves_rest(f, *r)` (requires `spec_moves_multi(f, m)`): at each node of the body, no `use_after_move` of a value that is not a token, a continuation or a linear value with a slot (`spec_uam_on_model`), and no `live_across_multi` of a value that is not a token or a linear value with a slot (`spec_lam_on_model`). The certificate calls it in place of `eff_moves` |
| `eff_refines` | `r ==> spec_eff_refines(f, p@, *r)` (requires `spec_flow_wf(f)`, as `linear_violations`): each chain is a path of its block; at each node of the body, each value of `live_linear` (computed with `propagate`) with a slot is live in the slot with its `on abort` flag, is not at its scope end, has an `Acquire` of the slot where the node gives it a new value, and has an abort point that keeps the slot where the node can abort, does not end the value (with a move, or with no move: `unwound_at`) and no local handler spares the value (`spared_at`); a value with no slot has none of the premises of `unconsumed`, `overwritten` and the first rule of `abort_unhandled`; a moved continuation has no `k`, and a use of a continuation has a `resume`; a value of the task rule of W0602 goes into a callee that aborts; for each token (an affine value or a `once` value with a slot, `spec_tok_ok`): the slot is live at the first node exactly when `spec_tok` holds, a use has a `Consume` of the slot with that state, and a `once` token at a `multi` node has a copy point with the slot live exactly when `spec_held` holds; for each linear value with a slot (`spec_lin_use_ok`, `spec_lin_copy_ok`): a use has a node that takes the value out of the slot with the state of the first node, a live slot there means that the value is not moved, and a `once` or `!Move` value that the frame holds across a `multi` node is live at a copy point |

`proofs/link` (`eff_refine_link.rs`, `thm_eff_refines_sound`) proves that
`spec_eff_refines` and `eff_embed::spec_eff_ok` give no `unconsumed`,
`overwritten`, `abort_unhandled` or (for a continuation) `use_after_move` on
the facts at a node of the body. `weft_check::proof` calls `eff_refines` on
each mirror that passes `eff_check`, then `eff_moves_rest` with the same map.
`affine_link::thm_eff_moves_model` gives `spec_eff_moves` (no `use_after_move`
and no `live_across_multi` at a node of the body) from `spec_eff_refines`,
`spec_eff_ok` and `spec_eff_moves_rest`. For the tokens and the linear values
with a slot this is a proof on the model; for the other pairs it is a check of
the spec rules on the facts.

## `eff_embed`: the mirror of the effects fragment

Track P stage L4. The input is a mirror of the effects fragment of a program
(`EffProg`): the modes of the operations of each effect, and the blocks. A
block has a signature (`caps`, `rets`, `kmode`, `lins`), a number of slots and
nodes. A node has one instruction (`Acquire`, `Consume`, `Call`, `Handle`,
`Perform`, `Resume`, `Return`), its successors and an annotation: `env`, `lin`
(for each slot, `None` or the `on abort` flag) and `k`. The view (`VProg`) has
`Seq` and `nat` in place of `Vec` and `usize`.

The spec functions copy the rules of the effects checker
(`proofs/effects/src/checker.rs`): `v_instr_ok` (the rules of each
instruction, with the abort rule and the multi rule at each suspension point),
`v_post`, `v_flows`, `v_entry`, `v_node_ok`, `v_block_ok` and `spec_eff_ok`.

| Exec function | Ensures |
| --- | --- |
| `eff_check` | `r is Ok ==> spec_eff_ok(p@)` |
| `has_mode`, `any_mode`, `all_abortable`, `no_lin`, `all_many`, `susp_ok`, `flows` | `r ==` the spec function |
| `post` | `Some(x) ==> x@ == v_post(...)` (`None` when an index is out of range) |
| `instr_ok`, `node_ok`, `block_ok` | `r ==>` the spec function |
| `remove_moves` | `final(lin)@ == v_remove_moves(old(lin)@, moves)`: the moved slots of a `Call` or a `Handle` are empty |
| `resume_allowed` | `r == v_resume_allowed(kmode)`: a clause whose mode is not `fail` (the rule of `resume`, W0504) |
| `rejected_uses` | `r@ ==` all of `uses@` if the mode is `fail`, else empty: the decision of W0504 that the type pass calls (`weft_sema::thir::typeck`, `Tc::cont_use`) |
| `eq_mode`, `eq_kmode` | `r == (x == y)` |

The mode of an operation is `OpMode { Once, Multi, Fail }`. A clause of a
`Fail` operation (`Fail.fail`) has no continuation: a `resume` there breaks the
rule of `resume`, and `proofs/link/src/eff_link.rs` (`thm_w0504_hyp`) proves
that a mirror that passes `rejected_uses` has no state `err_resume_fail` in the
effects model.

A `Handle` moves linear values into its body as a `Call` does (`moves`): `v_handle_ok` needs one live slot with the `on abort` flag of each linear parameter of the body and no duplicates, and `v_post` removes the moved slots. So a handled body can hold linear values, and a clause can stop the abort (`docs/plan/core-ir.md`, "Effects model: handlers that stop an abort as built").

`proofs/link/src/eff_link.rs` proves that `spec_eff_ok(p)` gives `check` of the
embedding of `p` in the effects model, and thus E1 to E5 and `no_stuck` for it.
The caller is the corpus test `crates/weft-check/tests/eff_embed.rs`: the glue
`weft_sema::factgen::eff_embed` makes the mirror from the facts
(`docs/plan/core-ir.md`, L4 part 3 as built). The unit tests run `eff_check` on the
probe of `proofs/effects/src/dead_copy.rs`, on its twin and on a block with a
linear value.

# Link proofs (B6)

Plan item B6 says: "Proofs link the exec core to the model". This crate
gives these proofs. Before this crate, only tests linked the exec core to the
models.

The exec core is `crates/weft-verified`. The checker and the interpreter run
it. The models are `proofs/borrowing` (group borrowing) and `proofs/effects`
(algebraic effects).

## Verify

Put Verus on `PATH`. Use the revision in `../VERUS_VERSION`. Then run:

```bash
cargo xtask verify-crate link   # runs `cargo xtask check-copies` first, then Verus
```

The results must be:

```text
check-copies: 63 included source files, no shadow copies, 0 verbatim copies identical
verification results:: 2004 verified, 0 errors
```

The count is from track P, the row form and the verdict (2026-12-07). Track P stage P5 part 2 gave 374 (with the Track P, the held reference of each load, adds `ir_held` (17) and `held_link` (10), to 1776. The sorted indexes (review of PR #272) add `sorted` (31) and bring `eff_names` to 42, `verdict` to 11 and `pair_index` to 2, to 1781. The caches of the W0301 search bring `sorted` to 47 and `w0301_search` to 48, to 1791. The input facts of the places add `input_facts` (14) and `input_link` (2), to 1807. The homes of the mirror variables bring `ir_held` to 26 (`mirror_homes`) and `held_link` to 12 (`thm_homes_faithful`, `thm_glue_w0301_homes`), to 1818. The check of the stores of the IR adds `ir_stores` (13) and `stores_link` (4), to 1835. A move of a borrowed `Rc` handle at a call with a reference to the handle itself brings `ir_rc` to 27 (`cell_arg`, `cell_call`, the index of the owned variables in `rc_moves_ok`), `rc_link` to 13 (`lemma_cell_set`, `ex_cell_body`) and the B1rc lemmas of the borrowing model by 2 (`lemma_cell_fp`, `thm_cell_moves_rc`), to 1843. Track P, a `resume` that passes up only what the handled body can do, adds `rups_effects`, `quiet_body` and `rups_quiet` to `eff_embed` and the `sig` argument to `eff_refine`, and `eff_link` gets `lemma_quiet_body`, to 1855. Track P, the bindings right after a call (`spec_after_call`), brings `ir_stores` to 16 (`call_touches`, `after_call` and its loop) and `stores_link` to 6 (`ex_after_call_nodes`, `ex_after_call_not_vacuous`), to 1860. Track P, a late binding of a copy (`spec_f_valid` in `spec_quiet`), adds `ir_refine::fact_valid_at` and `refine_link::lemma_lfp_closed`, to 1862. Track P, the abort rule of W0602 that reads `unwound_at` (`flows_linear::spec_abort_live`, `eff_refine::spec_live_ok`), changes no count: 1862. Track P, kept slots and stop capabilities (`Sig::kept`, `Sig::stops`), adds `effects/src/kept.rs` (`inv_c`, 13 lemmas) and `lemma_b_unwind_keep` of the effects model, `kept_abortable`, `abort_rule`, `is_stop`, `stops_only` and `inert` with their loops to `eff_embed`, and `lemma_abort_rule` and `lemma_inert` to `eff_link`, to 1889. Track P, near capabilities (`Sig::near`: a perform through the handler of a body whose clauses resume first does not abort), adds `effects/src/near.rs` (`inv_n`, 20 lemmas) and `lemma_resumes_facts` of the effects model, `near_clauses` with its loop to `eff_embed`, and `lemma_rf_entry` to `eff_link`, to 1913. Review of PR #359: an edge to node 0 of a block that starts with `resume` goes to pc 0, so it runs the `resume` again (`e_targets`), and `lemma_edge_target` proves that each edge goes to the instruction of its successor, to 1914. Track P, the variables of the stores through a reference (`ir_stores` to 22 with `via_ok`, `stores_link` to 11 with `thm_fact_trace_ir_trace`, `thm_glue_w0301_via` and `ex_via_ok_not_vacuous`), to 1925. ADR 0026, group 4 (`renews_at` in `moved` and `overwritten`), adds `flows::pair_in`, `flows::minus`, `lemma_moved_gen` and the gen lists of `eff_refine`, to 1930.
modules `tasks`, `window`, `factgen`, `ir_wf`, `ir_cells`, `ir_temps` and
`ir_embed`), and P6 adds three (`seq_map`, `remove_all` of the effects model and
`move_linked`); gap 2 adds the rest, to 402. Track P stage P2 part 2 adds 17
(the new rules of `factgen` and `factgen_link`), to 419. Track P stage P7a (gap 7) adds the four `flows` modules (61), to 480. Gap 10 (affine lifecycle
records) adds six, to 486: `fork_multi`, `consume_or_fault`, `fork_linked`,
`consume_fault_linked` and the examples `ex_multi_fork_resume`, `ex_fork_once_dup` (now `ex_fork_once_shared`) and
`ex_consume_after_abort`. The counts of `lifecycle`, `lifecycle_link` and `examples` are
from `verus src/lib.rs --crate-type=lib --verify-module NAME` at gap 10. Track P "W0405 against the task model" adds the modules `task_conflict` and `tasks_link` and the task model files `tasks` and `tasks_cfg`, to 552. The core module `tasks.rs` has the name `slot_tasks` here. Track P gap 6 adds `w0301` and `w0301_link`, to 661. Track P stage P8 adds
the closure values (`clo_link`, and the closure instructions and kinds of
`ir_embed`), to 713. Track P gap 1 adds `ir_embed::accepts`, `lemma_accepts` and
`thm_ir_w0301_no_ub_checked`, to 723. Track P stage L4 (2026-12-04) adds the mirror `eff_embed`
(41), `eff_link` (13), `eff_examples` (3) and the effects development: the checker,
`inv_a`, `inv_b`, E1 to E5 and `no_stuck` (the files `checker`, `scope`,
`scope_steps`, `lexical`, `own`, `own_steps`, `safety` and `progress`), to 895. Track P gaps 3 and 4 add `summary_check` (6), `modular` (34) and `summary_link` (4), to 939. Track P gap 5 adds `footprint_link`, to 970. Track P gap 8 (L5) adds `eff_rows` (11) and `rows_link` (12), to 993. L5 part 2 adds `eff_sites` (23), `eff_escape` (2), the model files `made_site` (4) and `per_op` (6) of the effects development, `sites_link` (11) and `escape_link` (5), to 1044. The moves into a `handle` (handlers that stop an abort) add `remove_moves` to `eff_embed` (42), to 1045; the effects development (`proofs/effects`, with `stop.rs`) gives 176. Track P stage P4 part 3, third step (a reference with more than one place) adds B1m (`multi`), L2-multi (`multi_link`) and the group sets of `ir_embed` and `embed_link`, to 1100. Track P gap 8, W0504, adds the mode `fail` (`eff_embed` 47; `eff_link` 15 with `thm_w0504_hyp` and `lemma_eff_ok_w0504`; the effects development, with `fail.rs`, gives 182), to 1107. Wildcard places (the group sets are infinite sets `ISet<Group>`, rule 4 for the own argument) add the lemmas of `den` and `call_vars` to `embed_link` and `multi_link`, to 1114. The sparse searches of `flows::reach_targets` (the release scale test) add 9, to 1123. Rule R-LATE (`kont_late` 11, `late_link` 4, `exit_clause` of `lifecycle` and `exit_linked` of `lifecycle_link`) adds 17, to 1140. The translation validation of the borrowing mirror adds `ir_refine` (26) and `refine_link` (6), to 1172. The translation validation of the effects mirror adds `eff_refine` (37) and `eff_refine_link` (6), to 1215. The checks of the nodes in no body (`eff_rest`, `flow_wf` and `ir_rest`, review of PR #248) bring `eff_refine` to 43, `eff_refine_link` to 7, `ir_refine` to 34 and `refine_link` to 7, to 1231. Track P, a closure value that holds more closure values (`JoinClo`), adds 4 (`cat_caps` of `ir_embed`, `lemma_cat_same_m` of `multi_link` and `lemma_cat_clos_from` of the borrowing model), to 1235. The direct check of W0302, W0502 and W0503 on the facts brings `eff_refine` to 47 (`moves_multi`, `none_mapped`, `eff_moves`) and `eff_refine_link` to 12 (`thm_eff_moves_sound` and the vacuity guard `ex_eff_moves_not_vacuous` with its facts and maps), to 1244. Track P, the glue inputs (the gen sets, the cover and the prune step) adds `glue` (35) and `glue_link` (11), to 1290. Track P, the fact copies, adds `copies` (29) and `copies_link` (7), to 1326. The tokens of the effects mirror (W0302, W0502 and W0503 on the model) bring `eff_refine` to 62 and add `affine_link` (7), to 1348. Track P, the W0301 search of the checker, adds `w0301_search` (52), the evidence of `flows::reach_targets` (`first_labels`, 6) and `search_link` (6), to 1412. The other values on the effects model (the linear values, the copy rule with `spec_held`, the copy rule of a linear value and `eff_moves_rest`) bring `eff_refine` to 73 and `affine_link` to 11, to 1427. The gen lists of the references into the same places, kept in the cache of the W0301 search, add 2 to `w0301_search`, to 1429. Plan stage F16 (the capture of a continuation into a value) adds the guards `ex_capture_ok` and `ex_capture_after_resume_rejected` to `eff_examples` (5) and `lemma_a_capture` and `lemma_b_capture` to the effects development (the counts of `eff_embed`, `eff_refine`, `eff_link` and `eff_refine_link` do not change), to 1433. Track P, the row form and the verdict, adds `ids` (47), `tables` (10), `verdict` (20) and `tables_link` (8), to 1518. Track P, the load of a reference that a referent holds (`Load`), adds new cases only (`embed_instr`, `instr_groups_ok_m`, `lemma_node_groups`), so the count stays 1518. Track P, the rules of signatures, calls and tasks, adds `sig_rules` (48), `task_modes` (18) and `vrules_link` (9), to 1593. The look-ups by key of these rules (review of PR #268) add `pair_index` (7) and bring `sig_rules` to 51 and `task_modes` to 19, to 1604. Track P, the borrows through `Rc` handles (B1rc), adds `ir_rc` (23), the borrowing model file `rc` (46) and `rc_link` (11), to 1684. Track P, the effect names and the input flags, adds `eff_names` (50) and `names_link` (5), brings `tables` to 16 (`param_rooted`, `task_flags`, `RootKind`, `TaskKind`) and `vrules_link` to 13 (`lemma_pin_closed_same`, `lemma_task_facts_same`, `thm_checker_task_rules`, `ex_input_flags_not_vacuous`), to 1749. Track P, the composition of the certificates (item T12), adds `cert` (10) and `cert_link` (5): 15 more than the count before it, to 1940. The complete `eff_check` (`lemma_post_some`, `lemma_rets_wf` in `eff_embed`) and `e4_handle_before` of the effects model bring the count to 1943. Track P, the homes of the facts (trusted-base item T5), brings `ir_held` to 32 (`home_owned`, `homes_owned`, `named_pairs` and their loops) and adds `homes_link` (5: `thm_homes_owned`, `thm_glue_w0301_owned`, `ex_owner_rows`, `ex_owner_pairs`, `ex_homes_owned_not_vacuous`), to 1954. Trusted-base item T3, the records of the facts in the verified types (`TPlace` with `TPlace::is_wildcard` and `TPlace::is_one_place`, `THandler` with its own effect), adds 4, to 1958. ADR 0026, group 4 (`renews_at` in `moved` and `overwritten`), adds `flows::pair_in`, `flows::minus`, `lemma_moved_gen` and the gen lists of `eff_refine`, to 1963. Trusted-base item T5, the exact homes (`cert::borrowing_cert` gives all the pairs to `mirror_homes`; `ir_held::named_pairs` and its loop are removed, `ir_held` to 30; `thm_homes_owned` gives the home of each pair exactly), brings the count to 1963. Track P, tasks that give a value back (`EmbedInstr::InvokeRet`: the three new exec functions of `ir_embed`, and `lemma_anchor_caps_not_killed` in `embed_link`; L2-multi accepts an `Invoke` with a result), brings the count to 1967. Track P, wide closure values (the B1m covers `cfg_soundness_w` with its lemmas in the borrowing model, B1rc with covers, `clo_sub` and `wide_ok` in `instr_groups_ok_m`, `embed_wide` and `lemma_cap_sub` in `embed_link`, `lemma_clo_sub_refl` in `multi_link`, and the new exec functions of `ir_embed`), brings the count to 2004. The per-module counts of `tasks` and `window` are not recorded.

| Module | Verified | What it is |
| --- | --- | --- |
| `places`, `dataflow`, `lifecycle` | 27, 16, 16 | Included from `crates/weft-verified/src/` |
| `slot_tasks` | not recorded | Included from `crates/weft-verified/src/tasks.rs` (plan stage R0z Z9c-A, P1). The module has the name `slot_tasks` here, because `tasks` is the task model. |
| `task_conflict` | 12 | Included from `crates/weft-verified/src/` (W0405 for one task: `active` and the conflicts; `rules.rs::tasks` calls it) |
| `tasks`, `tasks_cfg` | in the total | Included from `proofs/borrowing/src/` (B4 and B4+) |
| `window` | not recorded | Included from `crates/weft-verified/src/` (plan stage R0z Z9c-B, P2) |
| `factgen` | in the total | Included from `crates/weft-verified/src/` (track P stage P2: the reference-fragment rules of the fact templates) |
| `ir_wf` | in the total | Included from `crates/weft-verified/src/` (track P stage P3 part 1: the IR edge rules V1, V2, V3, V7; `weft_ir::verify` calls them) |
| `ir_cells` | in the total | Included from `crates/weft-verified/src/` (track P stage P3 part 2: the IR cell rules V4, V5, V6 on bit sets, and V4 on each path from the entry; `weft_ir::verify` calls them) |
| `ir_temps` | in the total | Included from `crates/weft-verified/src/` (track P stage P3 part 3: the IR rule V12, one `Live` of each temporary and the order of the frame end; `weft_ir::verify` calls it) |
| `ir_held` | 17 | Included from `crates/weft-verified/src/` (track P, held references: `held_ok` checks that the held reference of each load of the borrowing mirror is the value of the last store into its cell; `weft_check::proof` calls it) |
| `ir_refine` | 35 | Included from `crates/weft-verified/src/` (track P, glue validation: the translation validation `refines` of the borrowing mirror against the W0301 facts, and `ir_rest` for the nodes in no body; `weft_check::proof` calls them) |
| `eff_refine` | 73 | Included from `crates/weft-verified/src/` (track P, effects glue validation: the translation validation `eff_refines` of the effects mirror against the facts mirror `FlowFacts`, with the rules of the tokens (`spec_tok_ok`) and of the linear values (`spec_lin_use_ok`, `spec_lin_copy_ok`), `eff_rest` for the nodes in no body, `eff_moves_rest` for W0302, W0502 and W0503 on the facts of the pairs that the model does not decide, and `flow_wf`; `weft_check::proof` calls them) |
| `glue` | 35 | Included from `crates/weft-verified/src/` (track P, the glue inputs: `gens_exact` compares the gen sets of the W0301 facts with `invalidated_at` of the spec on the input relations; `ir_cover` and `eff_cover` compute the nodes in a body from the maps; `ir_same_verdict` and `eff_same_verdict` compare the verdicts of the spec before and after the prune step; `weft_check::proof` calls them) |
| `copies` | 29 | Included from `crates/weft-verified/src/` (track P, the fact copies: `w_facts`, `flow_facts`, `fact_graph` and `body_map` make the flat forms of the facts from the row form `FactRows`, with exact postconditions `spec_w_of`, `spec_flow_of`, `spec_graph_of` and `spec_map_of`; `lemma_rows_error` gives the W0301 error of the spec on the rows) |
| `w0301_search` | 48 | Included from `crates/weft-verified/src/` (track P, the W0301 search: `errors` decides `error(R, P)` of the spec on the rows, with the exact postcondition `spec_hit == spec_rows_error`; the caches use the growing sorted index `Runs`; `rules.rs::invalidation` calls it) |
| `ids` | 47 | Included from `crates/weft-verified/src/` (track P, the row form: the id types, the trait `Id`, and the verified copies between typed relations and rows: `rows2`, `rows1`, `rows3` (`spec_ix2`, `spec_ix1`, `spec_ix3`), `ids2`, `ids1`, `lemma_rows_are_facts`; `weft-facts`, `flows::check` and `rules::tasks` call them) |
| `tables` | 16 | Included from `crates/weft-verified/src/` (track P, the row form: `fact_rows` makes `FactRows` from the typed tables of `FnFacts` with the exact postcondition `spec_rows_of`; `is_wild_step`, `is_one_step`; `FnFacts::rows` calls it; the input flags `param_rooted` (`s_param_rooted`) and `task_flags` (`s_task_flags`), which `rules.rs` calls) |
| `eff_names` | 42 | Included from `crates/weft-verified/src/` (track P: the numbers of the effect names (`names_of`, one sort of all the names; two numbers are equal exactly when the names are equal) and `effect_rules`, which gives W0702, W0705, W0805, W0803, W0801 and W0802 with the exact postcondition `s_hits_exact`; `rules.rs` calls it) |
| `verdict` | 11 | Included from `crates/weft-verified/src/` (track P, the verdict: `error_ids` gives the typed W0301 errors of the hits, `uncovered` gives exactly the violations that no error diagnostic holds, with a sorted index of the keys; `rules::invalidation` and the driver call them) |
| `pair_index` | 2 | Included from `crates/weft-verified/src/` (track P, review of PRs #268 and #272: a sorted index of the keys `(a, i)`; `has_pair` gives exactly the membership of a key; `sig_rules` and `task_modes` use it) |
| `sorted` | 47 | Included from `crates/weft-verified/src/` (track P, review of PR #272: the sorted indexes, a merge sort and a binary search with exact postconditions, and the growing index `Runs`; `eff_names`, `pair_index`, `verdict` and `w0301_search` use them) |
| `input_facts` | 14 | Included from `crates/weft-verified/src/` (track P, the input facts of the places that the bridge gives to the spec: `place_facts` and `step_pairs`, with exact postconditions) |
| `sig_rules` | 51 | Included from `crates/weft-verified/src/` (track P: W0402, W0703, W0312, W0203, W0204, W0605 and W0406 with exact postconditions; the Datalog rules of `pointwise`, `within` and `inside_stated`; `rules.rs` calls them) |
| `task_modes` | 19 | Included from `crates/weft-verified/src/` (track P: W0401, W0403 and `stealable` with exact postconditions; `pinned` as a least relation; `rules.rs::tasks` calls them) |
| `vrules_link` | 9 | L-vrules: `thm_mutates_on_tables`, `thm_checker_mut_rules`, `thm_checker_call_rules` (the decisions are the relations of the spec on the copy of the row form of the tables), `thm_within_model` and `thm_inside_model` (the place relations in the B3 footprint model), and the vacuity guards `ex_sig_rules_not_vacuous`, `ex_call_rules_not_vacuous`, `ex_task_modes_not_vacuous`; with the input flags: `thm_checker_mut_rules` computes `param_rooted`, `thm_checker_task_rules` and `lemma_task_facts_same` (the task rules with `task_flags`), and the guard `ex_input_flags_not_vacuous` |
| `names_link` | 5 | L-names: `thm_w0702_names_model` and `thm_started_names_model` (no W0702, or no W0805 and W0803, on the facts: the row check passes on the numbers of the checker, and the mirror of `rows_link` keeps the rules), and the vacuity guard `ex_effect_names_not_vacuous` |
| `input_link` | 2 | L-input: `thm_input_places` (on the rows of the tables and their `WFacts`, the bridge gives exactly `s_parent`, `s_unstable`, `s_wildcard`, `s_one_place`, `w0301::s_step_alias` and `sig_rules::s_step_within`, the input relations that the verified rules name) and the vacuity guard `ex_input_places_not_vacuous` |
| `ir_embed` | in the total | Included from `crates/weft-verified/src/` (track P stage P4 part 1: the embedding check of the reference facts of a body; no caller yet; P8: closure values) |
| `w0301` | in the total | Included from `crates/weft-verified/src/` (track P gap 6: the gen sets of W0301; `rules.rs` calls it) |
| `flows`, `flows_linear`, `flows_multi`, `flows_moves` | 39, 9, 21, 7 | Included from `crates/weft-verified/src/` (track P stage P7a, gap 7: the flow analyses of W0302, W0304, W0501, W0502, W0503, W0601, W0602 and W0604, with exact postconditions over the facts mirror `FlowFacts`; the checker calls them). P7 (L4) can state its theorems over their spec functions. |
| `model`, `soundness`, `cfg` | 2, 24, 7 | Included from `proofs/borrowing/src/` (base model and B1) |
| `multi` | 10 | Included from `proofs/borrowing/src/` (B1m: a set of possible groups for each reference) |
| `layout`, `layout_proof`, `layout_examples` | 5, 34, 25 | Included from `proofs/borrowing/src/` (B3) |
| `effects::model`, `effects::checker`, `effects::scope`, `effects::scope_steps`, `effects::lexical`, `effects::own`, `effects::own_steps`, `effects::kept`, `effects::near`, `effects::safety`, `effects::progress` | in the total | Included from `proofs/effects/src/` by `src/effects/mod.rs` (the model, the checker, the invariants and the theorems E1 to E5 and `no_stuck`; L4). The files refer to each other with `super::`, so they are a module of their own here: `crate::model` is the borrowing model. Until L4 only `model.rs` was included, as `effects_model`. |
| `summary_check` | 6 | Included from `crates/weft-verified/src/` (track P gap 3: the summary check; `weft_sema::analysis::callgraph::infer` calls it) |
| `modular` | 34 | Included from `proofs/borrowing/src/` (gap 4: `modular_soundness`) |
| `eff_embed` | 47 | Included from `crates/weft-verified/src/` (track P stage L4: the mirror of the effects fragment and its exec check `eff_check`) |
| `eff_rows` | 11 | Included from `crates/weft-verified/src/` (track P gap 8, L5: the row checks of W0702, W0805 and W0803; `eff_names::effect_rules` calls them) |
| `eff_sites` | 23 | Included from `crates/weft-verified/src/` (L5 part 2: `resolve_chain`, `made_site_core`, `pass_ops`, `kept_clauses`; `frames.rs` and `clause.rs` of `weft-sema` call them) |
| `eff_escape` | 2 | Included from `crates/weft-verified/src/` (L5 part 2: `first_escape`, the decision of W0313 for a capability; `analysis::clause` calls it) |
| `effects::made_site`, `effects::per_op` | 4, 6 | Included from `proofs/effects/src/` by `src/effects/mod.rs` (the models of the made-site rule and of the clause runs per operation) |
| `places_link` | 29 | L1: rule 3 and the B3 model |
| `footprint_link` | 30 | L1b: footprints, `within`, `overlaps` and `W0301::overlaps` (track P gap 5) |
| `dataflow_link` | in the total | L2: `propagate` and the B1 CFG checker; L2-free (`thm_w0301_no_ub_l`: `Alloc` and `Free` with a locals annotation, track P stage P5 part 2) |
| `clo_link` | 17 | L2-clo: `propagate` and the B1 CFG checker with closure values (`MkClosure`, `Invoke`, `CopyClo`, `CallClo`), with `Alloc` and `Free` (track P stage P8) |
| `w0301_link` | in the total | L2-gen: the spec `invalidated_at` of the verified gen sets is the `invalidated_at` of L2 on B1 facts |
| `factgen_link` | in the total | L2-K: the facts of the verified kernel at a B1 call and at a B1+ `Free` are the `uses` and `invalidated_at` of L2 |
| `lifecycle_link` | 11 | L3: the lifecycle state machines and the effects machine |
| `tasks_link` | 9 | L4-tasks: W0405 of the checker and the access rule of the task model |
| `eff_link` | 15 | L4: the mirror of the effects fragment and the effects checker; W0504 and the mode `fail` (`thm_w0504_hyp`, `lemma_eff_ok_w0504`) |
| `eff_examples` | 5 | L4: vacuity guards; F16: `ex_capture_ok`, `ex_capture_after_resume_rejected` |
| `rows_link` | 12 | L5: the row checks and E1, E4, with the vacuity guards `ex_rows_ok`, `ex_rows_rejected`, `ex_started` |
| `sites_link` | 11 | L5 part 2: `eff_sites` and the models `made_site`, `per_op`, with the vacuity guards `ex_made_site`, `ex_pass_kept` |
| `escape_link` | 5 | L5 part 2: W0313 (`first_escape`) and rule (d), E1, E4, with the vacuity guard `ex_escape` |
| `summary_link` | 4 | L-sum: the summary check and the callee effect (gaps 3 and 4) |
| `examples` | 34 | Vacuity guards and gap witnesses |
| `multi_link` | 18 | L2-multi: `thm_w0301_no_ub_m`, L2 with a set of groups for each reference (`points_into` with more than one place) on B1m |
| `eff_refine_link` | 12 | L4-glue: `thm_eff_refines_sound`, `thm_eff_body_sound` (with `eff_rest`, all nodes), `thm_eff_moves_sound` (with `eff_moves`: no W0302, W0501, W0502 or W0503 on the facts) and `thm_glue_effects` (a mirror that passes `eff_check` and `eff_refines`, and a body that passes `eff_moves`, give no W0601, W0602, W0501, W0302, W0502 or W0503 error on the facts of the checker), with the vacuity guards `ex_eff_refines_not_vacuous` and `ex_eff_moves_not_vacuous` |
| `affine_link` | 11 | L4-tokens: `thm_tok_use_sound` and `thm_lin_use_sound` (no W0302 or W0502 of a token or of a linear value with a slot at a node of the body), `thm_tok_copy_sound` (no W0503, all three rules, of a token or of a linear value with a slot at a node of the body), `thm_eff_moves_model` (with `eff_moves_rest`: `spec_eff_moves`), `thm_glue_tokens` (with `thm_glue_effects`: these results on the facts of the checker, and each `Consume` of a run of the embedding finds a live value), with the vacuity guards `ex_tok_not_vacuous`, `ex_lin_use_not_vacuous` and `ex_held_not_vacuous` |
| `held_link` | 12 | L2-held: `thm_held_slot_trace` (with `held_ok`, each run in which a load reads the cell of its root is a run of the B1 CFG of the mirror) and `thm_glue_w0301_held` (`thm_glue_w0301` for these runs), with `lemma_step_keeps`, `lemma_cell_inv` and the vacuity guard `ex_held_ok_not_vacuous` |
| `stores_link` | 11 | L2-stores: `thm_ir_trace_slot_trace` (with `stores_ok`, each run in which the cells change only at the stores of the IR is a slot trace) `thm_glue_w0301_stores` (`thm_glue_w0301_homes` for these runs), `thm_fact_trace_ir_trace` (with `via_ok`, each run in which a store through a reference changes only the roots that the facts change at its node is such a run) and `thm_glue_w0301_via`, with `lemma_cell_next`, `lemma_fact_store_at` and the vacuity guards `ex_stores_ok_not_vacuous`, `ex_after_call_not_vacuous` and `ex_via_ok_not_vacuous` |
| `homes_link` | 5 | L2-homes: `thm_homes_owned` (with `homes_owned` and `mirror_homes` of all the pairs, the mirror variable of each pair has the home `x` exactly when its variable of the facts is owned at `x`, and a mirror variable with a home has a variable of the facts owned there, or it is a new parameter of the glue with the root `x`) and `thm_glue_w0301_owned` (`thm_glue_w0301_via` with these checks), with the vacuity guard `ex_homes_owned_not_vacuous` |
| `ir_stores` | 22 | Included from `crates/weft-verified/src/` (track P, the check `stores_ok` of the stores of the IR against the homes, and the check `via_ok` of the variables of the stores through a reference against the facts; `weft_check::proof` calls them) |
| `refine_link` | 8 | L2-glue: `thm_refines_sound`, `thm_refines_body_sound` (with `ir_rest`, all nodes) and `thm_glue_w0301` (a mirror that passes `refines` and `accepts` gives no W0301 error on the facts of the checker), with `lemma_lfp_closed` and the vacuity guard `ex_refines_not_vacuous` |
| `glue_link` | 11 | L-glue-in: `thm_glue_w0301_raw` (one body, with the gen sets of the spec), `thm_glue_w0301_all` (all bodies of a component: no W0301 error of the spec on the input relations), `thm_glue_w0301_pruned` (the same on the facts after the prune step), `thm_glue_effects_all` and `thm_glue_effects_pruned` (W0601, W0602, W0302, W0501, W0502 and W0503, with `eff_moves_rest` and `affine_link::thm_eff_moves_model`), with the vacuity guards `ex_gens_exact_not_vacuous`, `ex_cover_not_vacuous`, `ex_same_not_vacuous` |
| `cert_link` | 5 | L-cert (item T12 of `docs/plan/trusted-base.md`): `thm_cert_borrowing_body` (a body with the verdict `Proved` of `cert::borrowing_cert`: `thm_glue_w0301_via`), `thm_cert_borrowing_rc` (`thm_ir_rc_no_ub_checked`), `thm_cert_borrowing_all` (each body proved: `thm_copies_w0301_pruned`), `thm_cert_effects_body` (`cert::effects_cert`: `thm_glue_tokens`) and `thm_cert_effects_all` (`thm_copies_effects_pruned`) |
| `cert` | 10 | Included from `crates/weft-verified/src/` (track P, item T12: `borrowing_cert` and `effects_cert`, all the checks of each certificate on one component; `weft_check::proof` calls them) |
| `copies_link` | 7 | L-copies: `thm_copies_w0301_all` and `thm_copies_w0301_pruned` (no W0301 error of the spec on the rows of the checker), `thm_copies_effects_pruned` (no `unconsumed`, `overwritten`, `abort_unhandled`, `use_after_move` or `live_across_multi` on the copy of the rows), `lemma_island_mapped`, with the vacuity guards `ex_copies_not_vacuous` and `ex_flow_copy_not_vacuous` |
| `search_link` | 6 | L-search: `thm_search_decides`, `thm_search_accepts` (a reference with no hit has no W0301 error of the spec on the rows), `thm_search_is_the_facts_relation` (the hits are `spec_f_error` of the facts of the mirror theorems), `thm_search_agrees_all` and `thm_search_agrees_pruned` (where the certificate checks pass, the checker has no hit), with the vacuity guard `ex_search_not_vacuous` |
| `tables_link` | 8 | L-rows: `thm_rows_are_the_tables` (the rows of a relation are the typed facts of the relation of `FnFacts` with the same name), `thm_error_ids_exact` and `thm_checker_errors` (the typed W0301 errors of the checker, from the tables of `FnFacts`, are exactly the W0301 errors of the spec on their row form), `thm_flow_ids_exact`, `thm_cover` (after the driver adds a diagnostic for each index of `uncovered`, an error diagnostic holds each violation), with the vacuity guards `ex_tables_not_vacuous`, `ex_error_ids_not_vacuous` and `ex_cover_not_vacuous` |
| `embed_link` | in the total | L2-IR: the B1 CFG of a mirror that passes `embed_errors`; the hypotheses of L2-multi as lemmas (each variable has a set of groups) |
| `ir_rc` | 27 | Included from `crates/weft-verified/src/` (track P, B1rc: the side table `EmbedRc` of the borrows through `Rc` handles, its check `rc_ok`, and `rc_moves_ok`, no move of a handle that the body borrows through except at a call with a mutable reference to the handle itself, on the mirror and the rows of the facts; `weft_check::proof` calls them) |
| `rc` | 46 | Included from `proofs/borrowing/src/` (B1rc: shared `rc` objects that handles own) |
| `rc_link` | 13 | L2-rc: `thm_ir_rc_no_ub` and `thm_ir_rc_no_ub_checked` (borrows through `Rc` handles), with the vacuity guard `ex_rc_moves_not_vacuous` |

The proofs do not use `assume`, `admit`, `external_body`, or new axioms.

### CI

`cargo xtask verify` runs this crate, and the CI job runs `cargo xtask verify`.
`cargo xtask verify-crate link` runs `cargo xtask check-copies` first. The list of
included files is `INCLUDES`.

## The glue and its hypotheses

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
mirror gives the affine values and the `once` values a token, and the linear values a
slot; `affine_link` proves W0302, W0502 and W0503 on the model for them. The effects
certificate checks these codes directly on the facts only for the values that the
model does not decide (`eff_refine::eff_moves_rest`, `thm_eff_moves_model`): a value
with no slot in the frame of the node, and `live_across_multi` of a continuation. The instructions of the borrowing mirror against the IR are not validated. The held reference of each load is checked on the mirror
(`crates/weft-verified/src/ir_held.rs`, `link/src/held_link.rs`): it is the value of the last
store into the cell of the root of the load on each path, so the theorems hold for the runs in
which a load reads that cell (`thm_glue_w0301_held`). The homes of the mirror variables are
verified (`ir_held::mirror_homes`, `thm_homes_faithful`, `thm_glue_w0301_homes`), and the home of
each variable of the facts is checked against the owner rows of the facts (`ir_held::homes_owned`,
`link/src/homes_link.rs`, `thm_glue_w0301_owned`). The cells change only at the stores of the IR that the
mirror explains (`crates/weft-verified/src/ir_stores.rs`, `link/src/stores_link.rs`,
`thm_glue_w0301_stores`); the variable of each store through a reference is checked against
the places that the facts change at its node (`ir_stores::via_ok`, `thm_glue_w0301_via`); the
list of the stores and the value of each store stay glue. The inventory of the glue that is
not proved is in `docs/plan/trusted-base.md`.
`ret_ok` (part of `facts_ok`) holds for the `in` form of ADR 0005: the model anchors a
returned reference at an ancestor of its argument, and for a mirror that passes the
embedding check `ret_ok` is a lemma (`lemma_anchor_not_killed`). The flat forms of the facts that the
verified checks read (`WFacts`, `FactGraph`, `FlowFacts` and the map of each body) are
verified copies of one row form of the facts (`crates/weft-verified/src/copies.rs`,
`link/src/copies_link.rs`): each row is in the copy, and the copy has nothing else, so
the theorems are about the rows of the checker (`thm_copies_w0301_pruned`,
`thm_copies_effects_pruned`). The row form is the verified `tables::fact_rows` of the typed relations of
`FnFacts` (`spec_rows_of`, `link/src/tables_link.rs`). The typed W0301 errors of the
checker are exactly the errors of the spec on it (`thm_checker_errors`), and the driver
gives each violation an error diagnostic (`verdict::uncovered`, `thm_cover`). Only the
names of the fields (each relation is the field of `FnFacts` with the same name), the
copies of the place and variable records into the tables, and the keys of the cover are
glue; a test compares the rows with the input facts of the spec.
`bound_before_use` and `no_gen_kill` hold on each corpus function with no
expected error (the lints of `hypotheses.rs`), but no proof shows them.

## How the crate uses the sources

The crate does not copy definitions. `src/lib.rs` includes the source files
with `#[path]`. Thus each theorem is about the code that the checker runs,
and about the model definitions that the soundness proofs use. Verus
verifies the included files again in this crate.

A copy can drift from its source. An include cannot. If a change to an
included file breaks a link theorem, `cargo xtask verify-crate link` fails.

`cargo xtask check-copies` makes sure of these things:

1. `src/lib.rs` and `src/effects/mod.rs` include exactly the files in the
   list `EXPECTED` of the script. Each include has the form `#[path = "..."]` on a line of its own.
   Each included file exists, and its home crate declares it as a module,
   with no `cfg` attribute. Thus the link uses the files that the home crate
   verifies.
2. No file of this crate defines an item with the name of an item of an
   included file. The check finds items at each indentation and with each
   visibility.
3. Each verbatim copy is identical to its source item. A verbatim copy is a
   block between `// COPY OF <path>: <item>` and `// END COPY`. The path is
   relative to `proofs/link`. Today the crate has no verbatim copies.

## L1. Places (`src/places_link.rs`)

The exec core has rule 3 as `spec_invalidates` and `invalidates`. The B3
model (`proofs/borrowing/src/layout.rs`) has the Weft rule as `lkills`.

### The embedding

| Exec step | Model step |
| --- | --- |
| A stable step of kind `k` | `Field(kind_code(k))` |
| An unstable `Variant { id }` | `Variant(id)` |
| Another unstable step of kind `k` | `Kid(kind_code(k))` |

`kind_code` is injective. Thus the embedding is injective
(`lemma_emb_step_injective`), and the model stability of an embedded step is
the exec stability (`lemma_emb_step_unstable`).

`to_lplace` makes the structured model place from the flat path. A `Kid` step
closes a hop. Each other step goes into the tail. The B3 checker builds its
places in the same way (`lpost`). `lemma_flat_to_lplace` proves that the flat
path of the result is the input path.

For the places that sema makes: a struct field becomes `Field(id)`. A variant
becomes `Variant(id)`. An unstable element and a `Box` target become `Kid`
steps. A fixed array element and a stable pointer target become stable
`Field` steps.

### Theorems

| Theorem | Statement |
| --- | --- |
| `thm_lkills_implies_invalidates` | For all places: if `lkills` kills the embedded reference, then the roots are equal and `spec_invalidates` holds. The checker kills at least what the model kills. This is the soundness direction. |
| `thm_invalidates_exact` | If `alias_exact(m, p)`: `(rm == rp && spec_invalidates(m, p)) == lkills(lplace(rm, m), lplace(rp, p))`. |
| `lemma_typed_alias_exact` | Places without split steps, whose stability is a function of the steps before a position and the kind (`typed_by`), have `alias_exact`. Sema gives this property: the type fixes the stability. |
| `thm_invalidates_exact_typed` | The corollary: exactness for typed places without split steps. |
| `thm_split_sound` | For all places, also with split steps. `coarse` changes each split side to the elements step. If `lkills` kills the coarse reference, and no position has the two sides of one split (`no_opposite`), then rule 3 invalidates the reference. |
| `thm_split_exact`, `thm_split_exact_typed` | Let the coarse places have `alias_exact` (for example, typed coarse places). Then rule 3 is exactly `lkills` on the coarse places and `no_opposite`. |
| `thm_rcheck_lcheck` | Put rule 3 into the B3 checker in place of `lkills` (`rcheck`). Read each model step as an exec step through a decoding `d` that keeps the stability (`keeps_stab`). If `rcheck` accepts a program, the B3 checker accepts it. |
| `thm_rule3_layout_sound`, `thm_rule3_layout_sound_from_start` | With `layout_soundness`: if `rcheck` accepts a program, no run of it has UB. There is no use after free, no type confusion, and no access outside the layout of a type. |
| `invalidates_in_model` | The exec comparison of the checker (`Ctx::invalidates`: the same root, then `invalidates`). Its result is rule 3. If the model kills, the result is true. With `alias_exact`, the result is the model predicate. The same holds for the coarse places of split places. The proof uses only the postcondition of `invalidates`. |

### Split steps

The B3 model has no split steps. A split side `[..k]` or `[k..]` names a part
of the elements at the same position (`spec_step_within`). The link reads
each split side as the elements step with the same stability (`coarse`).
Sema gives a split side the stability of the elements step of its type.

The model cannot express that the two sides of one split are disjoint. Rule
3 adds exactly this fact. `thm_split_sound` and `thm_split_exact` fix the
alias table of split steps. `Elem` aliases each side. Sides of different
splits alias. The same side of one split aliases itself. Only the two sides
of one split do not alias. A change to this table breaks the theorems.

The plain embedding (without `coarse`) gives the two sides different labels.
Then `alias_exact` is false, and the plain exactness fails
(`ex_split_alias_not_in_model`). No embedding can make split places exact:
step aliasing is not transitive (`[..1]` aliases `[2..]`, and `[2..]`
aliases `[1..]`, but `[..1]` does not alias `[1..]`). The model compares
steps by equality, and equality is transitive.

## L1b. Footprints (`src/footprint_link.rs`)

The exec core has `within`, `overlaps` and `inside_stated` (`places.rs`), and
`W0301::overlaps` (`w0301.rs`), which is `overlaps(P, Q)` of `spec/weft.dl`
with the wildcard rules. The checker uses them for the signature cover
(W0703, W0312), the overlap of arguments and of task places (W0405), the
stated places of a result (W0203, W0204) and the task rules (W0605).
`Ctx::overlaps` in `crates/weft-check/src/rules.rs` calls `W0301::overlaps`.
`Ctx::inside_stated` calls `places::inside_stated`. `Ctx::within` calls
`places::within`. L1b gives these functions a meaning in the B3 model.

### The footprint

A concrete location is a root and a concrete path: model steps, each with an
index. The index selects one kid of a `Kid` step.

| Definition | Meaning |
| --- | --- |
| `lfoot(lp, r, c)` | The B3 footprint of the model place `lp`: `r` is the root of `lp`, and the flat path of `lp` is a prefix of the steps of `c`. |
| `side_ok(cut, s, i)` | If `s` is a split side `[..k]` or `[k..]`, the index `i` is below the split point `cut(k)`, or at or above it. Else true. |
| `foot(cut, root, p, r, c)` | The footprint of the exec place `(root, p)`: `lfoot` of the coarse model place `lplace(root, coarse(p))`, and `side_ok` at each position of `p`. |
| `istep(w, at, p)` | The place that the footprint of the place `p` of the facts `w` comes from. Inside a one-place wildcard place `W`: the one unknown place `at(W)`, then the steps of `p` below `W`. Else the outermost wildcard base of `p` (`p` itself if it has none). |
| `at_ok(w, at)` | Each `at(W)` is inside the outermost wildcard base of `W`: the steps of the base are a prefix. |
| `wfoot(w, at, cut, p, r, c)` | The footprint of the place `p` of the facts: `foot` of `istep` at the root of `p`. |

`lemma_lfoot_parts` proves that `lfoot` is the B3 footprint of a mutable
argument: a location is in `lfoot(lp)` exactly when its structured place is
in the inline part of `lp` (the same hops, a longer tail) or in a kid that
`lp` owns (more hops, and the first new hop goes through the tail of `lp`
and more: `owned_under`). These are the parts that `lcallee_effect` lets a
callee change (`in_mut_region`, `kid_mut`, `full_fp`).

The split points `cut` and the places `at` are free. Each theorem holds for
all split points and all places `at` with `at_ok`.

### Theorems

| Theorem | Statement |
| --- | --- |
| `thm_overlaps_sound` | For all places and all split points: if the footprints of `(ra, a)` and `(rb, b)` have a common location, then `ra == rb` and `spec_overlaps(a, b)`. The split rows: two sides of one split have disjoint footprints, so `overlaps` can say false for them. `Elem` and each side, and sides of different splits, can share a location. |
| `thm_w0301_overlaps_sound` | For well formed facts (`s_wf`), all split points and all `at` with `at_ok`: if the footprints (`wfoot`) of two places of the facts have a common location, then `s_overlaps` holds: the spec of `W0301::overlaps`, all four rules of `overlaps` with the wildcard rules. Thus `Ctx::overlaps` is never false for two places whose footprints meet. |
| `lemma_istep_overlaps` | The step of `thm_w0301_overlaps_sound`: if the `istep` places overlap and the roots are equal, then `s_overlaps`. Inside one one-place wildcard place the head `at(W)` is common (`lemma_rebase`). Else the bases are prefixes (`lemma_istep_base`, `lemma_ovl_prefixes`). |
| `lemma_wfoot_in_base`, `lemma_wfoot_plain` | The footprint of a place is inside the footprint of its outermost wildcard base. A place with no wildcard place on its path has the footprint of its own steps. |
| `thm_within_footprint` | For all places and all split points: if `spec_within(m, d)` and `same_stab(m, d)` (the same stability at each position of `d`), then the footprint of `m` is inside the footprint of `d`. A split side is inside `Elem`, and inside the same side of the same split. |
| `lemma_typed_same_stab`, `thm_within_footprint_typed` | Typed coarse places (`typed_by`) have `same_stab`. Thus inclusion soundness holds for typed places with no extra hypothesis. |
| `lemma_prefix_within` | A place is within each of its prefixes, with the same stability. |
| `thm_inside_stated_sound` | If `spec_inside_stated(a, d, wild, base)`: for a wildcard place, the base exists, and the footprint of `a` is inside the footprint of the base. Else the footprint of `a` is inside the footprint of `d`, and a mutation of `d` does not kill a reference into `a` (not by rule 3, not by `lkills` on the embedded places, and not by `lkills` on the coarse places). |
| `lemma_w0301_ov_sound` | The hypothesis `ov_sound` of L4-tasks for the overlap of the checker: if the overlap function covers `W0301::overlaps` (`ov_covers`) and the model group of each place is inside its `istep` place (`groups_ok`), then `ov_sound` holds, with the wildcard rules. |
| `w0405_check_w0301`, `thm_w0405_no_race_w0301` | `w0405_check` and `thm_w0405_no_race` with places of the facts and `ov_sound` discharged by `lemma_w0301_ov_sound`. |
| `within_in_model`, `overlaps_in_model`, `w0301_overlaps_in_model`, `inside_stated_in_model` | The exec tests of the checker (the root test, then the verified function; `W0301::overlaps` compares the roots itself). The proofs use only the postconditions of `within`, `overlaps`, `W0301::overlaps` and `inside_stated`. |

| Example | What it shows |
| --- | --- |
| `ex_footprint_not_vacuous` | Vacuity guard: with the split point 2, kid 1 is in the footprints of `v.f[..k]` and `v.f[]`. Kid 2 is in the footprint of `v.f[k..]` and not in that of `v.f[..k]`. |
| `ex_within_needs_same_stab` | Gap witness: `spec_within` does not compare the stability. A stable field is within an unstable field with the same id, but the footprints are disjoint. |
| `lemma_at_ok_base` | Vacuity guard: `at(W)` = the base of `W` meets `at_ok` for all facts. |

### Limits

* Only the soundness directions. The link does not prove that `overlaps`
  is false for disjoint footprints, or that `within` is true when one
  footprint is inside another. `overlaps` is true for steps that the model
  makes disjoint (for example the same field id with a different stability).
* `thm_within_footprint` needs `same_stab`. Sema gives it for typed places
  (`lemma_typed_same_stab`). The link does not prove that sema makes typed
  places (see "Stability that does not come from the type" below).
* The wildcard footprint is a model choice: a wildcard place can be anywhere
  in its outermost base, and the places in one one-place wildcard place
  share one unknown place. The link does not prove that sema gives
  `wildcard` and `one_place` facts with this meaning.
* `groups_ok` is a hypothesis of the W0405 discharge: the group of each place
  extends its `istep` place. `gsteps` has no split steps, so a place with a
  split side in its base has no `gsteps` group with `groups_ok`; the B4 task
  model has no split steps. `ov_covers` says that the overlap closure of
  `rules.rs::tasks` is `Ctx::overlaps`; the closure is not verified code.
* `Ctx::within` and `Ctx::inside_stated` compare the roots in `rules.rs`.
  The link function takes the roots. `Ctx::inside_stated` takes the parent
  of a wildcard place as its base. The link does not prove that the parent
  is the place without the last step (`w0301::s_place_wf` states it for the
  facts of W0301).
* The signature cover (W0703, W0312) and the stated places (W0203, W0204,
  W0605) have no model theorem that uses these results: B1 assumes that a
  callee changes only places inside its summary. The diagnostics that use
  `within` (`diagnose.rs`) and the oracle (`weft-interp`) call `within`
  directly. Only `within_in_model` covers them.

## L2. Dataflow (`src/dataflow_link.rs`)

The checker computes W0301 for one reference `v` with `propagate`. The B1
model (`proofs/borrowing/src/cfg.rs`) accepts a CFG with each annotation that
passes `cfg_check`. The model treats `v` as invalid at node `n` if `v` is not
in `ann[n].vars`.

### The facts of a B1 CFG

| Checker fact | Link definition |
| --- | --- |
| `rebound_at(v, n)` | `binds`: a `Borrow`, `Child` or `Copy` into `v`, or a `Call` or `Invoke` whose result goes to `v` |
| `uses(v, n)` | `uses`: the source of `Child`, `Copy`, `Read` and `Write`, and each argument of a `Call` |
| `points_into(v, Path)` | The static group `g[v]`. `gsteps` gives its weft steps: label `l` becomes `.l[]`, a stable field and an unstable element step. |
| `invalidated_at(v, n)` | `invalidated_at`: a mutable argument `a` of the `Call` at `n` has `grp_invalidates(g[a], g[v])`, that is the same root and `spec_invalidates` |
| `invalid(v, n)` | `lfp`: `spec_in_lfp` with `gen = invalidated_at` and `kill = binds` |

`lemma_grp_invalidates` proves that `grp_invalidates` is the B1 kill rule
(`strict_child`).

`spec/weft.dl` has more `invalidated_at` rules: a free of an owner
(`frees_at`), a wildcard place (`wild_at`) and a place that a call lends
(`lends_mut`). The link definition has only the call rule. So the theorems
apply to `v` only when these other rules do not fire for `v`. The other rules
only add nodes to `gen`, so the checker set gets larger and the checker
rejects more. The link does not prove this step. L2-gen (below) proves that
on B1 facts (no wildcard, lend or free) the spec relation with all its rules
is the link definition, and that the checker computes the spec relation.

### Hypotheses

The link does not prove these hypotheses. Agreement with the spec does not test
them: the checker and the spec run on the same facts. Only tests check the facts:
the sema unit tests, the corpus diagnostics and the B6 lints that
`crates/weft-check/tests/hypotheses.rs` runs (see `bound_before_use` below).

* `facts_ok`. Sema must give these facts: the CFG is well formed for
  `propagate`, each binding gives the static group that the model gives,
  the labels fit into a step id, and each borrowed local exists. The CFG has
  no closure instructions.
* `facts_ok` also has `ret_ok`. This is not a sema fact. It is a B1
  acceptance condition: the anchor group of a returned reference (the group of
  its argument less the last `up` labels) is not killed by the call. The `in`
  form of ADR 0005 needs it: `pick(w: &World, e: &Entity in w.entities[]) ->
  &Entity in w.entities[] / mut(w.entities)` called as `pick(&w, x)` with
  `x = &w.entities[0]` kills the group of `x`, but the anchor `w` stays (the
  model resolves the result again from `w` in the new heap). For a mirror
  that passes the embedding check, `ret_ok` is a lemma
  (`lemma_anchor_not_killed`), so `thm_ir_w0301_no_ub` covers the `in` form
  (`ex_ir_in_form`).
* `w0301_ok`: the checker accepts. No node uses a reference in the fixpoint.
* `bound_before_use`: `unb` covers each node where a reference can be unbound,
  and no node uses a reference there. No proof shows that sema gives this. The
  lint `lints/unbound_use.dl` finds a use where a reference can be unbound.
  `crates/weft-check/tests/hypotheses.rs` runs it, and `lints/gen_kill.dl` for
  `no_gen_kill`, on each corpus function with no expected error, and requires
  no lint. Functions with an expected error can fail it (`stored_in_loop` in
  `tests/programs/37_fn_values.wf`).

### Theorems

| Theorem | Statement |
| --- | --- |
| `thm_lfp_annotation_checks` | Soundness: the annotation `lfp_ann` passes `cfg_check`. It keeps `v` valid exactly outside the fixpoint and outside `unb`. |
| `thm_w0301_no_ub` | With `cfg_soundness`: if W0301 accepts, no run that follows the CFG edges has UB. |
| `thm_must_invalid_in_lfp` | The soundness direction as sets. Let W0301 accept. At a node where every accepted annotation marks `v` invalid, the fixpoint or `unb` holds. |
| `thm_model_invalid_contains_lfp` | Minimality: each annotation that passes `cfg_check` with the static groups marks `v` invalid on the fixpoint of `gen` minus `kill`. This holds for each B1 CFG, also with closures. |
| `lemma_lfp_contains_eff` | The checker fixpoint (all of `gen`) contains the fixpoint of `gen` minus `kill`. |
| `thm_dataflow_exact` | Let no node both invalidate and rebind `v` (`no_gen_kill`). Then `lfp_ann` passes `cfg_check`, and each accepted annotation marks `v` invalid on the whole fixpoint. |
| `invalid_at` | The exec `propagate` on the CFG edges with the `gen` and `kill` vectors of `v` returns `lfp`. The proof uses only the postcondition of `propagate`. |

### Which direction

Let `must` be the set of nodes where each accepted model annotation with the
static groups marks `v` invalid.

* Soundness needs `must` inside the checker set. If `facts_ok`, `w0301_ok`
  and `bound_before_use` hold, `must` is inside the checker set plus `unb`
  (`thm_must_invalid_in_lfp`). `thm_w0301_no_ub` gives soundness directly.
  `facts_ok` excludes closures.
* For each B1 CFG, the fixpoint of `gen` minus `kill` is inside `must`
  (`thm_model_invalid_contains_lfp`).
* If no node both invalidates and rebinds `v`, that fixpoint is the checker
  fixpoint. Then, with the hypotheses above, the checker set and `must` are
  equal outside `unb` (`thm_dataflow_exact`).
* A B1 `Call` that mutates `r` and returns `v` into `r` both invalidates and
  rebinds `v`. There the checker marks `v` invalid after the node, but the
  model keeps the new `v` valid (`ex_gen_and_kill`). Thus the checker set is a
  strict superset on such nodes. Sema binds the result of a call at a separate
  `let` node after the call (`weft-cli facts` shows `mutates_at` at the call
  node and `rebound_at` at the next node). Thus sema CFGs do not have this
  shape.

## L2-clo. Dataflow with closure values (`src/clo_link.rs`)

Track P stage P8 (`docs/ir.md` 9.2). The B1 model has B2+ (`CopyClo` and
`CallClo`, `proofs/borrowing/README.md`). The checker treats a closure value
as a holder of references: it points into each captured group. So it runs
W0301 for each closure value `c` too, with the same `propagate`:

| Checker fact | Link definition |
| --- | --- |
| `invalidated_at(c, n)` | `cinvalidated_at`: the node invalidates one of the captured groups of `c` (rule 3 at a call, an invoke or a call with closure arguments, or a free of its root) |
| `rebound_at(c, n)` | `cbinds`: a `MkClosure` or a `CopyClo` into `c` |
| `uses(c, n)` | `cuses`: an `Invoke` of `c`, a `CallClo` that passes `c`, a `CopyClo` from `c` |

For a reference, `invalidated_at_c` adds the captured groups of the invoked
closure value or of the closure arguments to the argument list of the call
(`call_sgroups`: an invoke is a call, B2), and `uses_c` adds the captured
references of a `MkClosure` and the explicit arguments of an `Invoke` and a
`CallClo`. The static captured groups are a map `cg`; `instr_groups_ok_c`
needs `cg[clo]` to be the groups of the captured references of each
`MkClosure` into `clo`, the same groups for a `CopyClo`, no result for an
`Invoke` and a `CallClo` (the two-node call), and an `Invoke` that is not
one-shot. A `Call` can have a result (gap 2). The `gen` of a reference is
masked by its bindings (`gen_seq_c`, as `lfp_e` of L2), so a call can
invalidate and bind the same variable. `cunb` is the `unb` of the closure
values (`cbound_before_use`).

| Theorem | Statement |
| --- | --- |
| `thm_lfp_annotation_checks_c` | The annotation that holds each reference and each closure value exactly outside its fixpoint and its `unb`, with the locals `ls`, passes `cfg_check`. |
| `thm_w0301_no_ub_c` | With `cfg_soundness`: if W0301 accepts each reference and each closure value, no run that follows the CFG edges has UB (an invoke of a closure value whose capture is dead, a closure argument with a dead capture). |

## L2-IR. The embedding of the reference facts (`src/embed_link.rs`)

Track P stage P4 part 1 (`docs/plan/p4-l2ir.md`, `docs/ir.md` 9.1).
`ir_embed::embed_errors` checks a mirror of the reference fragment of a
body: one instruction for each fact node (`Borrow`, `BorrowPath`, `Child`, `Copy`,
`Read`, `Write`, the `Main` node of a `Call`, `Nop`), the successors, the
group of each variable, and the facts of the checker at each node
(`rebound_at`, `uses`, `invalidated_at`). If its result is empty, the facts
are the facts of the instructions (the checker can only have more uses and
invalidations, and fewer kills), and `unb` exists.

`embed` maps the mirror to a B1 CFG with the two-node call of `ir §9.1`: a
`Call` has no result, and a `CallRet` and its `Ret` node give the result
through a hidden variable (gap 2, below). `Nop` is a call with no arguments.

Part 3 adds two things. The reference parameters of the mirror (`params`)
are bound in the B1 start state (`embed_ss0`) to their groups, so no edge
goes into node 0, and the checker kill of a parameter at the entry is not a
binding. A checker kill of a variable that the instruction does not bind is
the end of an old version (`spec_ends`): `unb` holds from that node on, so no
node uses the old version after it. `lemma_embed_lfp` then gives: the B1
fixpoint of a variable is in the checker fixpoint, or the variable is
unbound there.

| Theorem | Statement |
| --- | --- |
| `lemma_embed_facts_ok` | If the check passes, `facts_ok` holds on `embed(b)` with the groups of the mirror. |
| `lemma_embed_bound` | The `unb` of the check gives `bound_before_use`. |
| `lemma_embed_no_gen_kill` | `no_gen_kill` holds for each variable: a `Call` binds nothing. |
| `lemma_embed_lfp` | The B1 fixpoint of a variable is inside the fixpoint of the checker facts of the mirror. |
| `lemma_anchor_not_killed` | For a `CallRet` node of a mirror that passes the check, `ret_ok` holds: the anchor group is not killed. |
| `lemma_hid_not_in_lfp` | The hidden variable of a call result is not in the checker fixpoint. |
| `thm_w0301_no_ub_e` (`dataflow_link`) | L2 with the fixpoint `lfp_e`, whose gen is masked by the bindings, so a node can invalidate and bind one variable (a `Call` with a result). |
| `thm_ir_w0301_no_ub` | If the check passes and the checker accepts the facts of the mirror, no run of `embed(b)` has UB. |
| `lemma_accepts`, `thm_ir_w0301_no_ub_checked` | Track P gap 1: `spec_accepts` of the verified `ir_embed::accepts` (which `weft check --proof-coverage` runs) is `mirror_accepts`. So if `embed_errors` gives no error and `accepts` gives true, no run of `embed(b)` has UB. |

Track P stage P8 adds closure values to the mirror. `EmbedBody::clos` gives
the kind of each variable: `None` for a reference, and `Some(caps)` for a
closure value whose captured references are the reference variables `caps`
with their `is_mut` flags. The mirror has `MkClosure`, `CopyClo`, `Invoke`
and `CallClo`; `embed` maps them to the B1 instructions (an `Invoke` with no
result, not one-shot). The check needs: each reference operand is a
reference and each closure operand a closure value (`spec_kinds_ok`), a
`MkClosure` and a `CopyClo` give the captured references of the closure value
that they bind, each captured reference is a reference of the body
(`spec_clos_shape`), and the checker invalidates each closure value with a
captured group that the node invalidates (`spec_invalidates`). The arguments
of a call of the mirror are `spec_eff_args`: the explicit arguments, then the
captured references of the invoked closure value or of the closure
arguments. `lemma_sgroups` proves that these are the groups of the B1 call,
and `lemma_embed_clfp` that the B1 fixpoint of a closure value is inside the
checker fixpoint of the mirror (or `unb`). `thm_ir_w0301_no_ub` now uses
`thm_w0301_no_ub_c` (in place of `thm_w0301_no_ub_e`): its reference
fixpoint is masked by the bindings too, so it covers a `CallRet` and its
hidden variable. A closure value that is a parameter is bound in
`embed_ss0` with its captured groups.

Wide closure values. A closure list that holds itself (`fs = Next(|| ...,
fs)` in a loop) or a family of closure values with other captured references
has no exact list. `EmbedBody::wide` marks the closure values whose kind is a
cover (`spec_is_wide`; an empty list if there is none). For a wide closure
value, `spec_cap_sub` needs each captured reference that the instruction gives
to be in the kind, with the same flag or a mutable one (`spec_cap_in`); for
another closure value it needs the same list. A closure value that is not wide
gets no wide source (`CopyClo`, `JoinClo`), and an `InvokeRet` runs no wide
closure value. `embed_wide(b)` is the set of the wide closure values of the
mirror. `instr_groups_ok_m` takes it and uses `clo_sub` of the borrowing model,
so `thm_lfp_annotation_checks_m` gives `cfg_check_w`, and
`thm_w0301_no_ub_m` and `thm_ir_rc_no_ub` use `cfg_soundness_w` and the B1rc
theorem with covers (`cfg_soundness_rc` with `w`). A cover only gives the checker
more groups: a run never has a captured reference that the checker does not
kill.

The glue (track P stage P4 part 2) is `weft_sema::factgen::embed::mirror` (now `mirrors`).
It builds the mirror of a component from the IR statement of each node that
binds a reference (`dst = &x`, `dst = &(*s)[i]`, `dst = &(*s).f[i]`,
`dst = copy s`, and a reference parameter at the entry) and from the facts.
`crates/weft-check/tests/embed.rs` runs it on each component of the corpus
and runs `embed_errors` on each mirror: 1023 of 2852 components are in the
fragment (253 with references), and each one passes. On each mirror with
references, the test also adds a false end and drops a use: the check
finds each change. With part 3 (parameters and the end of a version), 1057
of 2880 components are in the fragment.

Part 3, second step: `weft_sema::factgen::embed::mirrors` gives one mirror
for each body of a component. A closure body and a clause body are islands
of the facts with an entry node of their own, so each is a B1 body. Its
entry binds its kills at the start, and the captured references of the maker
that it uses are parameters (B2: the run of the body in the maker is a call
that uses them). 1525 of 2880 components have each body in the fragment, and
2984 of 4931 bodies are in it (1422 closure or clause bodies). Each one
passes. The dropped invalidations of rule 3 at a call are now in the test
(72 of 72 found).

Gap 2 (the call result, the `in` form): a call with a result is two mirror
nodes. The `Main` node is `CallRet { args, arg, up, path }`: B1 `Call` with
`ret: Some(Ret { dst: hid(n), arg, up, path })`, where `hid(n)` is a hidden
B1 variable (`usize::MAX + 1 + n`) of that node. The `Ret` node is
`Ret { dst, call }`: B1 `Copy { dst, src: hid(call) }`. The check needs the
`Ret` node to follow only its call, the group of `dst` to be the group of the
argument plus `path`, and the anchor group (`spec_anchor_ok`) not to be
invalidated by the call. A `CallRet` node both invalidates and binds its
hidden variable, so `no_gen_kill` is false there. `dataflow_link` has a
second fixpoint `lfp_e` whose gen is masked by the bindings, and
`thm_w0301_no_ub_e`. The glue maps the call `Ret` node
(`factgen::embed::call_rets`, `call_ret_instr`). 1569 of 2880 components and
3039 of 4931 bodies (795 with references) are in the fragment; each one
passes (377 false ends, 736 dropped uses and 101 dropped invalidations found).
Fields (track P stage P4, B1 with the layout of B3): the group of a place
has one label for each step into a child group (an unstable `Elem` or a `Box`
`Deref`). The label names the segment from the start of the parent group to
that step. An inline step (a field, an element of an array, a variant
payload) adds no label: `proofs/borrowing/src/erase.rs` proves that the B1
view with the inline steps erased has no use after free on B3 runs
(`layout_cfg_no_uaf`). The mirror has `BorrowPath { dst, x, path }` for a
borrow of a place below a local through child groups (`&v[i]`, `&w.f[i]`),
and `embed` maps it to the B1 `BorrowPath`. The glue maps `&x.f` to a
`Borrow`, `&(*s).f` to a `Copy`, `&(*s).f[i]` to a `Child`, and a borrow in
a closure body through a captured reference (`&(*env.k)`) to the captured
variable of the maker. A change through a field above a reference into
another field is out of the fragment (B1 changes the whole allocation).
After the merge with gap 2 and P5 part 3, 3445 of 5006 bodies are in the
fragment (1760 of 2905 components, 1214 bodies with references). Each one
passes; 92 of 92 bent paths found.

Part 3, third step: a reference with more than one place. Each variable of
the mirror has a set of possible groups (`EmbedBody::groups:
Vec<Vec<EmbedGroup>>`), one for each of its places. `embed_groups` maps them
to B1 group sets, and `embed_cgroups` maps the captures of a closure value to
sets. The lemmas above give the hypotheses of L2-multi (`facts_ok_m`,
`bound_before_use_m`, `w0301_ok_m`) for all the instructions of the mirror:
`BorrowPath`, closure values, `CallRet` and `Ret`, `Alloc` and `Free`.
`thm_ir_w0301_no_ub` and `thm_ir_w0301_no_ub_checked` now use
`thm_w0301_no_ub_m` and take a start state `ss0` with
`sel(ss0, embed_ms0(b))`: each reference parameter points into one of its
groups. The glue (`factgen::embed`) gives one group for each place of a
reference, and it merges the versions of a local that a join uses together
into one variable. 2027 of 3026 components and 4064 of 5299 bodies are in the
fragment (100 with a variable with more than one group), and each one passes.
The test also drops a group that a binding gives from a set with more than one
group (30 of 30 found).

Wildcard places (`docs/plan/core-ir.md` 6, "Borrowing model: wildcard places
as built"). A group of the mirror has a flag `wild`. A wildcard group stands
for each B1 group at or below it whose labels fit into a step id
(`den_at`, `den`), so `embed_gset` is an infinite set (`ISet<Group>`, also in
B1m and L2-multi: a vstd `Set` is finite). The verified check follows the
wildcard rules of W0301: `spec_below_at` kills a wildcard group when one path
is a prefix of the other (kill by overlap), and a non-wildcard group as
before (strict prefix). `spec_covers`, `spec_grow` and `spec_all_in` give the
groups of a binding: a wildcard source needs a wildcard destination at or
above it. The anchor of a result on a wildcard argument is a wildcard group
too (`spec_anchor_one` with `ga.wild`). Rule 4 of W0301 (a change through a
reference leaves it valid): an explicit argument that is the reference itself
does not invalidate it (`spec_is_own`; a captured reference has no such
rule), and the anchor of a result does not count the argument of the result.
The lemmas: `lemma_below_den` (B1 rule 3 on two groups that two mirror groups
stand for gives `spec_below_at`), `lemma_anchor_den`, `lemma_ext_den`,
`lemma_all_in`, `lemma_call_vars` and `lemma_inv_group` with the own
reference. In the corpus, 37 bodies in the fragment have a wildcard group;
the test drops an invalidation by overlap (3 of 3 found).

Loops over the elements of a buffer (`docs/plan/core-ir.md` 6, "Loops over the
elements of a buffer as built"). The glue maps an iterator over the elements of a
place (`it = Iter(elems q)`) to the borrow `&q[]`: a `Child` with the label of the
elements through a reference, a `BorrowPath` of a local, or a `Copy` when the elements
are inline (a slice: the facts give them no step). It maps the element of a `next`
that is not a scalar (`e = next it`) to a `Copy` of the iterator. These are
instructions that exist, so L2-IR and L2-glue apply with no new theorem:
`embed_errors`, `accepts` and `refines` check each such mirror. In the corpus, 2678
of 3064 components and 5002 of 5399 bodies are in the fragment (was 2649 and 4973).
The test `a_loop_over_the_elements_of_a_buffer_is_in_the_fragment` changes the
`next` copy to a `Nop` and the borrow of the elements to a copy of the buffer
reference: the embedding check finds both.

Kills and joins of locals (`docs/plan/core-ir.md` 6, "Kills and joins of locals
as built"). The re-entry edge of a `multi` resume goes from the end of the copied
region to a node where the copied locals exist. In the mirror, the `Copy` node of
the edge starts each such local again: an `Alloc` of it, a call that gets a new
mutable borrow of it (the call fills the allocation and changes each reference
below it), then the new bindings. The glue also binds the result of a `perform`,
a moved reference at the `Copy` node, and a write of a whole local into the
versions of its parts. These are instructions that exist, so L2-IR and L2-glue
apply with no new theorem. In the corpus, 2810 of 3064 components and 5147 of 5399
bodies are in the fragment (with the `Rc` borrows of B1rc). The test
`the_re_entry_of_a_multi_resume_and_the_bindings_of_a_kill_are_in_the_fragment`
changes the new `Alloc`, the fill call, the `Copy` binding, the `perform` binding
and the binding of a moved reference: the embedding check finds each.


Clauses that a `multi` resume runs again (`docs/plan/core-ir.md` 6, "Clauses that
a `multi` resume runs again as built"). The re-entry edge into a clause goes from
`Post` of the `handle` through a `Copy` node to the `Ret` of the clause node. The
glue now puts that `Copy` node in no body. It is an inert node of the refinement of
the clause body, so `ir_refine::refines` checks that its predecessors invalidate no
variable that the clause uses. These are rules that exist, so L2-IR and L2-glue
apply with no new theorem. In the corpus, 2870 of 3067 components and 5262 of 5464
bodies are in the fragment. The test `a_reentry_into_a_clause_comes_from_an_inert_node`
makes each such node not inert: `refines` fails.


Joins of part versions and the values of a handle (`docs/plan/core-ir.md` 6,
"Joins of part versions and the values of a handle as built"). At a join of
two paths that give a part different versions, the mirror reads a new variable:
on each edge into the join, a `Copy` of the version that is bound there. The
`Exit` node of a `handle` or a `scope` copies `_0` into `dest`; `PostValue`,
`AbortValue` and the result of a `resume` are new results. These are
instructions that exist, so L2-IR and L2-glue apply with no new theorem. In the
corpus, 2825 of 3064 components and 5177 of 5399 bodies are in the fragment.

Changes that B1 states with more invalidations (`docs/plan/core-ir.md` 6,
"Changes that B1 states with more invalidations as built"). A change of only
some places of a reference with more places, a change of a part above a
reference into another part, and a capture with more places: the glue builds
the mirror with the larger change. The body is in only when the embedding check
and `accepts` hold with it. L2-glue needs only the invalidations of the facts,
so it applies with no new theorem. In the corpus, 2830 of 3064 components and
5183 of 5399 bodies are in the fragment.

Split sides and inline fields (`docs/plan/core-ir.md` 6, "Split sides and inline
fields as built"). For a body that is out with a change of a part above a
reference, the glue gives a side of a split the group of the elements of its
collection and an inline field a group of its own. The body is in only when the
embedding check and `accepts` hold with these groups. These are groups and
instructions that exist, so L2-IR and L2-glue apply with no new theorem. In the
corpus, 2852 of 3067 components and 5209 of 5406 bodies are in the fragment.

## L2-glue. Translation validation of the borrowing mirror (`src/refine_link.rs`)

Track P, "Glue validation as built" (`docs/plan/core-ir.md` 6). The glue
`weft_sema::factgen::embed` makes the mirror of L2-IR from the IR and the facts.
No proof shows that the glue is correct. So `weft_check::proof` runs the verified
check `ir_refine::refines` on each mirror. Its input is the W0301 part of the facts
of the component (`FactGraph`: for each node its successors, `rebound_at`, `uses` and
the gen sets of the checker) and a map (`Refinement`) of the nodes of the body, of the
variables and of the inert nodes (nodes outside the body with an edge into it, whose
predecessors are inert too and which invalidate no variable that the body uses).
`refines` gives true only when `spec_refines` holds: each edge of the facts in the
body is a path of the mirror through nodes that kill no mapped variable, each use and
invalidation of the facts is in the mirror, the mirror kills a variable only where the
facts kill each variable that maps to it (and do not use it there) or where that variable
is valid in the facts (`spec_f_valid`: the node is not in the least fixpoint of its
`invalid` rules), and a variable with no mirror variable has no `gen` fact in the body or
no use there. The second case lets the glue bind a copy late, right before the first node
that reads or changes the value (`Retry::late`). The proof cuts the closed set of the
mirror to the least fixpoint of the facts (`lemma_lfp_closed`): a walk that ends where the
variable is valid does not reach a node of the fixpoint.

| Theorem | Statement |
| --- | --- |
| `thm_refines_sound` | If `spec_refines` and `spec_accepts` hold, no node of the body has a W0301 error on the facts (`spec_f_error`: `uses` and the least fixpoint of `invalid` of `spec/weft.dl`). |
| `thm_refines_body_sound` | With `spec_ir_rest` (the check `ir_rest` of the nodes in no body): no node of the body and no node in no body has a W0301 error on the facts. |
| `thm_glue_w0301` | With `thm_ir_w0301_no_ub_checked`: if the mirror passes `embed_errors`, `accepts` and `refines`, and the component passes `ir_rest`, the facts of the checker have no W0301 error in the body or at a node in no body, and no run of the B1 CFG of the mirror has UB. |
| `ex_refines_not_vacuous` | Vacuity guard: a body with a use passes `spec_refines`; the mirror without the use does not. |

Not validated: the instructions of the mirror against the IR (no IR semantics), the
facts against the IR (`facts_ok`, a hypothesis). The search of the checker is verified
code with the relation of the spec as its postcondition (L-search). The effects mirror has a validation of its own (L4-glue).

## L2-held. The held reference of each load (`src/held_link.rs`)

Track P, "Held references as built" (`docs/plan/core-ir.md` 6). A `Load { dst, src, held }`
of the mirror copies `held` into `dst`: the heap of the model holds no references, so the
glue selects a variable that stands for the reference in the slot. The checker runs the
verified check `ir_held::held_ok` on each mirror (after `refines`). Its input is the mirror
and the home of each variable (`homes`, from the glue: the root whose storage holds the
value of the variable). `held_ok` gives true only when `spec_held_ok` holds: for each load,
each group of `src` has one root `x`, `held` has the home `x`, and the node of the load is
not in the least fixpoint of "a different value can be in the cell of `x`"
(`spec_held_gen`, `spec_held_kill`): the start (unless `held` is a parameter with the home
`x`), a binding or a kill of another variable with the home `x`, and a node that can change
the storage of `x` (`spec_touches`: a mutable argument or captured reference of a call with
a group of root `x`, a `Write` through such a reference, an `Alloc` or a `Free` of `x`)
make it hold; a binding of `held` ends it.

A slot trace (`is_slot_trace`) is a run of the mirror with a cell for each root: a load
reads the cell of the root of `src` (`load_key`, `read_cell`), not `held`; a binding of a
variable with a home stores its value into the cell; a node that `spec_touches` a root can
put any value into its cell; each other cell keeps its value (`cell_next`). At the start,
the cell of the home of each parameter with a home holds its value (`slot_start`).

| Theorem | Statement |
| --- | --- |
| `lemma_step_keeps` | A B1 step of a mirror node that does not bind the mirror variable `v` keeps its value (a call result binds a hidden variable). |
| `lemma_cell_inv` | In a slot trace, at a node out of the fixpoint of a load (and not at the start, or `held` is a parameter with the home), the cell of the root holds the value of `held`. |
| `thm_held_slot_trace` | If `spec_held_ok` holds, each slot trace is a run of the B1 CFG of the mirror (`is_cfg_trace`). |
| `thm_glue_w0301_held` | `thm_glue_w0301` for slot traces: with `refines`, `ir_rest`, `embed_errors`, `accepts` and `held_ok`, no W0301 error on the facts of the checker in the body or at a node in no body, and no slot trace of the mirror has UB. No hypothesis says that `held` is the value in the slot. |
| `thm_homes_faithful` | With the homes of `ir_held::mirror_homes` (`spec_homes_of`), a mirror variable that a variable of the facts maps to has the home `x` exactly when that variable of the facts has the home `x`; a mirror variable that no variable of the facts maps to has a home only as a parameter that is the held reference of its loads (`spec_fresh_root`). So a binding of a mirror variable stores into the cell of `x` exactly when its variables of the facts store into the storage of `x`. |
| `thm_glue_w0301_homes` | `thm_glue_w0301_held` with the homes of `mirror_homes` from the pairs of the glue (the mirror variable and the home of each variable of the facts). |
| `ex_held_ok_not_vacuous` | Vacuity guard: a load of `o` through `p = &o` passes `spec_held_ok`, and a slot trace meets the hypotheses of `thm_held_slot_trace`; with a second store into `o` between the borrow and the load, the body does not pass. `mirror_homes` gives the homes of the guard from its pairs. |

The homes of the mirror variables (track P, the homes glue). Before, the glue
`mirror_homes` of `factgen::embed` merged the homes of the variables of the facts of
each mirror variable. When they did not agree, it gave the mirror variable no home. A
slot trace then did not store into a cell at a binding of that mirror variable, but the
IR stores into the storage of the home of each of its variables of the facts. Now the
verified `ir_held::mirror_homes` gives no homes at all in that case, so `held_ok`
refuses each load of the mirror. The corpus has no such mirror variable: the counts do
not change.

The home of each variable of the facts (`factgen::embed::homes_of`: the root of its owner
in the facts) is checked against the owner rows (L2-homes). Not validated: the mirror
variable of each variable of the facts (`Mirrored::vars`). That each store of the IR into the storage
of a root that a load reads is a binding of a variable with that home or a node that
`spec_touches` the root is checked (L2-stores). The storage of a root is one
cell: the abstraction of B1m, in which the value of a variable with references is one
reference with a set of groups.

A slot trace says how the cells of the roots that a load reads change (`slot_step`), and
nothing about the other cells: no load reads them.

## L2-stores. The cells change only at the stores of the IR (`src/stores_link.rs`)

Track P, "The IR stores of the homes, parts 3 to 5, as built" (`docs/plan/core-ir.md` 6).
The glue lists the stores of the IR at the nodes of a mirror (`factgen::stores::ir_stores`,
`to_verified`): `StoreRoot::Root(x)` writes the storage of `x`, `StoreRoot::Via(v)` writes
through the reference in mirror variable `v` (each root of the groups of `v`, as a `Write`
of B1), and `StoreRoot::Any` can write each root. The checker runs the verified check
`ir_stores::stores_ok` on each mirror after `held_ok`. It decides `spec_stores_ok`: each
store is at a node of the mirror; a store that can hit a root that a load reads is at a node
that binds a variable with that home or that `spec_touches` the root; and each node that
binds a variable whose home is a root that a load reads has a store that hits that root, or
comes right after calls that can change that root (`spec_after_call`: not the entry, and each
edge into the node comes from a node that `spec_call_touches` the root: a call with a mutable
argument with a group of the root). A call (`v.push(x)` with `&mut v`) changes the storage
behind its argument, but the IR has no store of the new value; the glue names that value with
a binding at the next node.

An IR trace (`is_ir_trace`) is a run of the mirror in which the cell of a root that a load
reads changes only at a store of the list that hits it, or at a node that `spec_touches` it
(`ir_cell_next`); at a store, and right after calls that can change the root
(`spec_after_call`), a binding of a variable with that home puts its value into the cell.

| Theorem | Statement |
| --- | --- |
| `lemma_cell_next` | With `spec_stores_ok`, `ir_cell_next` at a root that a load reads gives `cell_next`. |
| `thm_ir_trace_slot_trace` | With `spec_stores_ok`, each IR trace is a slot trace (`is_slot_trace`). |
| `thm_glue_w0301_stores` | `thm_glue_w0301_homes` for the IR traces: with `refines`, `ir_rest`, `embed_errors`, `accepts`, `held_ok`, `stores_ok` and the homes of `mirror_homes`, no W0301 error on the facts of the checker in the body or at a node in no body, and no IR trace of the mirror has UB. |
| `ex_after_call_not_vacuous` | Vacuity guard: a binding of the version of `o` right after a call with a mutable reference to `o` passes the check with no store. With a `Nop` or a `Write` through the reference before the binding, the check refuses. |
| `ex_stores_ok_not_vacuous` | Vacuity guard: the check accepts the stores of the guard of `held_link`, and an IR trace of one state meets the hypotheses of `thm_ir_trace_slot_trace`. With the store of the binding lost, with an `Any` store, or with a `Via` store through a reference to the root, at a node that does not change the root, the check refuses. |
| `lemma_fact_store_at` | With `spec_via_ok`, a store that can write a root as the facts say (`fact_store_at`) can write it as the list says (`spec_store_at`). |
| `thm_fact_trace_ir_trace` | With `spec_via_ok`, each fact trace is an IR trace. A fact trace (`is_fact_trace`) is an IR trace in which a store through a variable changes only the cells of the roots that the facts change at its node (`spec_facts_change`: a row `mutates_at(f, M)` with `node_of[f]` the node of the store and `M` a place of the root), not the roots of the groups of the variable. |
| `thm_glue_w0301_via` | `thm_glue_w0301_stores` for the fact traces, with `via_ok`. |
| `ex_via_ok_not_vacuous` | Vacuity guard: a store through `p` at the node where the facts change root 0 passes `via_ok`, and a fact trace of one state meets the hypotheses of `thm_fact_trace_ir_trace`. When the facts change root 9 there, the check refuses. |

The variables of the stores through a reference (track P, "The variables of the stores
through a reference as built", `docs/plan/core-ir.md` 6). The glue chooses the mirror
variable `v` of a `Via` store: the one variable of the local of the reference that the
node uses. Before, nothing checked that choice, and a wrong choice hides a store into a
root of the IR from the IR traces. The checker now runs the verified
`ir_stores::via_ok` on each mirror after `stores_ok`. It decides `spec_via_ok`: `v` has a
group of each root that the facts change at the node. So the premise of the runs of the
IR for such a store is now a premise on the facts (a write through a reference changes
only places of `mutates_at` at its node, part of `facts_ok`), not on the glue. The check
found a wrong choice in the corpus: `put_o` of `165_store_through_held_ref` writes
`(*(*out)[0]).o`, through the reference that `*out` holds, and the glue gave the variable
of `out`. Now the glue gives `Any` for a place with a second step through a reference;
the mirror of `put_o` has no load of that root, so no body leaves the fragment.

Not validated: the list of the stores is complete (the corpus test `ir_stores` compares it
with the bindings of the facts and with α), and at a store the value of the binding is the
value that the IR writes (L2-glue). The mirror variable of the reference of a `Via` store
is checked against the facts (`via_ok`); the map from the nodes of the mirror to the nodes
of the facts is the node table of the fact generator, which also gives the IR location of
each store.
Right after a call that changes a root, the value of the binding is the value that the call
left in the cell: the glue gives a choice of a copy of the old value and of each reference
argument whose groups the binding has (`factgen::embed::call_stores`), as the checker gives
the version of the local the places of all of them.

## L2-homes. The homes are the owner roots of the facts (`src/homes_link.rs`)

Track P, trusted-base item T5 (`docs/plan/trusted-base.md`). The traces of `held_link` and
`stores_link` put the value of a binding into the cell of the home of its variable. The
homes come from one pair for each variable of the facts with a mirror variable: the mirror
variable and the home of the variable of the facts (`factgen::embed::homes_of`). Before,
`homes_of` read the roots of the locals (`Roots::local_roots`), and the roots of the stores
of the IR (`factgen::stores::target`) read the same table, so a wrong root of a local moved
the homes and the stores in the same way. Now `homes_of` reads the owner rows of the facts
(`owner(Rt, V)`) and the place records. The verified certificate `cert::borrowing_cert`
runs the verified check `ir_held::homes_owned` on each mirror before `held_ok`
(verdict `Owners`). It decides `spec_homes_owned`: the
home of each pair is `Some(x)` exactly when the facts own its variable at the root `x`
(`spec_owned`: a row `owner(q, v)` with a place `q` of the root `x`). The certificate
computes the homes with `mirror_homes` from all the pairs (`spec_homes_of`): a pair with no
home is a claim too (the facts do not own its variable, so its mirror variable has no
home). A mirror variable of a local joins its versions, and each version has the owner row
of the local (the fact generator adds the owner rows before `Holders::finish`), so the
versions agree. Before, only the first version had an owner row, and the verified
`ir_held::named_pairs` (now removed) gave only the pairs with a home to `mirror_homes`.

| Theorem | Statement |
| --- | --- |
| `thm_homes_owned` | With `spec_homes_owned` and `spec_homes_of` of all the pairs, the mirror variable of each pair has the home `x` exactly when the facts own the variable of the facts of the pair at `x` (so a variable with no owner row gives no home), and a mirror variable with the home `x` has a variable of the facts owned at `x`, or it is a new parameter of the glue that no pair names, with the root `x` (`owned_home`). |
| `thm_glue_w0301_owned` | `thm_glue_w0301_via` with these checks: no W0301 error on the facts of the checker in the body or at a node in no body, no fact trace of the mirror has UB, and the homes of the traces are the owner roots of the facts. |
| `ex_homes_owned_not_vacuous` | Vacuity guard: variable 0 of the facts is owned at the root 0 and variable 1 has no owner. With mirror variables 0 and 1, the pairs `(0, Some(0))` and `(1, None)` pass the checks: mirror variable 0 gets the home 0 and mirror variable 1 no home. With one mirror variable for both, the pairs `(0, Some(0))` and `(0, None)` pass `homes_owned`, but `mirror_homes` refuses them. Another root or no home for variable 0, or a home for variable 1, fails `homes_owned`. |

The corpus test `ir_stores::the_homes_are_the_owner_roots_of_the_facts_and_a_wrong_root_is_refused`
gives the owner rows of each load root of a mirror another root (as a wrong root of the
local on the side of the homes only) and needs a refusal of the verified checks.
`cert_link::thm_cert_borrowing_body` uses `thm_glue_w0301_owned`. Not validated: the owner
rows against the IR (T1). They are facts of the checker (`frees_at` reads them), so a
wrong owner row is a wrong fact of the verdict too. The fact generator makes the owner row
of each local from `Roots::local_roots`, the table that the roots of the stores read, so a
wrong root in that table still moves both in the same way: item T5 is narrowed to T1, not
closed.

## L2-rc. Borrows through `Rc` handles (`src/rc_link.rs`)

Track P, B1rc. A mirror can borrow through an `Rc` handle: the node is a
`BorrowPath` of the group root of the object type, and the reference has a group
of the handle below its root (`h.*`). The side table `ir_rc::EmbedRc` names the
group roots, the handles (with the group root of the object type) and the nodes
that borrow through a handle. The verified check `ir_rc::rc_ok` gives
`spec_rc_ok`: a handle is not a group root; a borrow through `h` is a
`BorrowPath` of the group root of `h` into a reference with a group of `h` with a
path that is not empty; each other node names no group root, and a call with a
result has no mutable argument with the root group of a handle.
`weft_check::proof` runs `rc_ok` after `accepts`. A body that fails it is
outside the proofs, with the reason "a borrow through an `Rc` handle that B1rc
does not cover".

| Definition or theorem | Statement |
| --- | --- |
| `rc_rr`, `rc_hg`, `embed_rb` | The group roots, the map of each handle to its group root, and the handle of each node of `embed(b)`, from the table. |
| `lemma_rc_params` | The table gives the parameters of B1rc (`params_ok`): the roots and the handles are locals below `nl`, and no handle is a root. |
| `lemma_rc_cfg_ok` | If `spec_rc_ok` holds, `rc_cfg_ok` holds on `embed(b)` for each annotation whose sets for each reference are the group sets of the mirror (`ann_groups`). |
| `thm_ir_rc_no_ub` | If the mirror passes `embed_errors` and its facts pass the W0301 check, no run of `embed(b)` with shared objects (`is_rc_trace` of B1rc) has UB. The proof uses the annotation of the fixpoint of the checker facts (`multi_link::thm_lfp_annotation_checks_m`) and `cfg_soundness_rc`. |
| `thm_ir_rc_no_ub_checked` | The same with `accepts` in place of the W0301 check on the facts, and with `spec_rc_moves_ok` on the mirror, the rows of the facts and the map of the body (`rc_moves_ok`): the result also says that each node of the body that moves a handle that the body borrows through (`moved_at` of a variable that the root of the handle owns, or `moved_part` below that root) is a `Call` of the mirror with a mutable argument that is a reference to the handle itself (`spec_cell_call`), and that each step of the run at that call can take the object away from the handle (`fp_handle`, from `thm_cell_moves_rc` of B1rc). |
| `lemma_cell_set` | The set of a reference to a handle itself (`spec_cell_arg`: one group, the root group of the handle, not a wildcard group) has only the root group of the handle. |
| `ex_rc_moves_not_vacuous` | Vacuity guard: a body that borrows through handle 0 and moves a variable that root 0 owns fails `rc_moves_ok` if the mirror node of the move is a `Nop`; with a `Call` with a mutable reference to handle 0 itself there, `spec_rc_moves_ok` holds; with no borrow through a handle, it holds for the `Nop` mirror too. |

The vacuity guards of B1rc are in `proofs/borrowing/src/rc_examples.rs`: a run
that `rc_cfg_ok` accepts, a run with a `gc` step that it rejects and that has UB,
and an accepted run with `adopt` and `init` steps.

A handle loses its object in B1rc only at a mutable call argument at the root
group of the handle (a new value of the handle is such a call in the mirror) or
at a `Free` of the handle (`fp_handle`), and the check rejects a call with a
result that can give a handle a new value. B1rc does not model a move of a
handle: in a run the handle would keep its object while the new owner frees it.
So the glue gives the node that moves a handle that the body borrows through a
new mutable reference to the handle itself (a `Borrow` of the handle before the
call). At that call B1rc can take the object away (`thm_cell_moves_rc`). The
verified check `ir_rc::rc_moves_ok` reads the moves on the rows of the facts
(`moved_at`, `owner`, `moved_part`) and the mirror node of each move, and rejects
a body with a move of such a handle at a node that is not such a call;
`weft_check::proof` puts such a body outside the proofs (`RC_MOVED`), and
`thm_ir_rc_no_ub_checked` has `spec_rc_moves_ok` as a hypothesis.

## L2-K. The verified kernel at a B1 call (`src/factgen_link.rs`)

Track P stage P2 part 2. The facts of the `Main` node of a call come from
verified rules of `crates/weft-verified/src/factgen.rs`: the `read` (or
`mention`) fragment of each operand, and `call_main`. `call_main` takes
the parts of the summary after σ (`CallEff`) and gives `reads_at`,
`mutates_at` and `lends_mut` exactly (`spec_call_reads`,
`spec_call_mutates`, `spec_call_lends`). `weft_sema::analysis::apply::main`
calls it for each run node: a call of an item or of a function value, a
run of a value by a callee, a `perform`, a `resume` and an `on abort`
function.

The B1 instance of the inputs: each argument is a reference variable `v`,
so the access of its operand has the variables `[v]` (`b1_arg_uses`); a
B1 callee changes all that it reaches from a mutable argument, so the part
`muts` after σ is the group place of each mutable argument (`b1_changed`),
and the other parts are empty. This instance is a hypothesis about σ and
the summaries: the kernel does not compute them.

| Theorem | Statement |
| --- | --- |
| `thm_call_kernel_b1` | With the B1 instance, the node uses `v` exactly when L2 `uses(Call { args, ret }, v)`, and the kernel facts invalidate `v` (`spec_kills`: the first and the fourth `invalidated_at` rule of `spec/weft.dl`, with rule 3 on the group places) exactly when L2 `invalidated_at(Call { args, ret }, g, v)`. |
| `ex_call_kernel_kills` | Vacuity guard: one mutable argument; the kernel facts invalidate the child group, not the argument. |
| `thm_free_kernel_b1` | B1+ (`Free { x }`): with the variables of the local holding `sx` and the one `owner` row (the root place of `x`, owned by `sx`), the free rule of `invalidated_at` (`frees_at`, `prefix`) on the facts of the kernel `end` holds for the place of the group of `v` exactly when L2-free `invalidated_at(Free { x }, g, v)`, on a normal and on a cleanup path. |
| `lemma_end_frees_both` | The kernel `end` of the variables of a local frees (`frees_at`) the same roots on a normal path and on a cleanup path: the roots that a variable of the local owns (`factgen::lemma_end_frees`). |

Not linked: `Invoke` and `MkClosure` (L2 has no closures, `facts_ok`);
`Alloc` (the first value of a local is in `whole` and the holders, not in
the kernel); the `Ret` node of a call (`bind_dest` is not in the kernel; the
gap-2 `CallRet`/`Ret` embedding checks it on the mirror).

## L2-gen. The verified gen sets (`src/w0301_link.rs`)

Track P, gap 6. The checker takes the gen nodes of W0301 from
`crates/weft-verified/src/w0301.rs` (see its README). That module has a spec
copy of the rules of `spec/weft.dl` for `invalidated_at` (all nine rules,
`frees_at`, `wild_at`, `same_one`, `overlaps`, the footprint rule of
`mutates_at`) and proves `thm_gen_set`: a node `n` has
`s_invalidated_at(R, n)` if and only if `W0301::witnesses` gives a witness of
`n` that `counts` with `via = writes_via(n, R)`.

`b1_mirror(w, cfg, g, pl)` says that the facts `w` are the facts of a B1 CFG:
the place `pl(v)` of each variable has the steps `gsteps` of its group, the
roots of two places are equal when the roots of the groups are equal, no place
is a wildcard place, `points_into(v, x)` holds only for `x = pl(v)`, the
mutations of a node are the places of the mutable arguments of its `Call`, and
there are no lends, frees or `writes_via`.

| Theorem | Statement |
| --- | --- |
| `thm_b1_invalidated_at` | With `facts_ok` and `b1_mirror`: `s_invalidated_at(w, v, n) == invalidated_at(cfg[n].instr, g, v)` of L2. |
| `thm_b1_gen_seq` | The gen vector of the spec is `gen_seq`, so its fixpoint is `lfp` of L2. |
| `thm_b1_witnesses` | The chain: `gen_seq(cfg, g, v)[n]` holds if and only if the witnesses of the checker for the place of `v` have a witness of `n`. |
| `ex_w0301_gen_not_vacuous` | Vacuity guard: the facts of `let r = &w.f[]` and `mut(w.f)` are well formed, rule 1 fires, and `witnesses` gives node 0. |

Thus: the gen set of `rules.rs` is the spec `invalidated_at` (verified,
`thm_gen_set`), and on B1 facts the spec `invalidated_at` is the
`invalidated_at` that `thm_lfp_annotation_checks` and `thm_w0301_no_ub`
assume. The L2 note above ("The link definition has only the call rule")
stays true for the model: the B1 model has no wildcard, lend or free.

## L2-multi. A set of groups for each reference (`src/multi_link.rs`)

The facts of the checker give a reference a set of places (`points_into`).
L2-multi takes a static map of group sets `g: Map<Var, ISet<Group>>` and the
B1m model (`proofs/borrowing/src/multi.rs`). `invalidated_at_m` is rule 3 on
some pair of groups (a group of a mutable argument above a group of the
variable), or a free of the root of some group of the variable. An explicit
argument that is the variable itself does not count (`gs_invalidates_m` with
`call_vars` and the own variable; rule 4 of W0301). The sets are `ISet<Group>`:
a wildcard set is infinite.

| Theorem | Statement |
| --- | --- |
| `thm_lfp_annotation_checks_m` | If `facts_ok_m`, `locals_ok`, `w0301_ok_m` and `bound_before_use_m` hold, the annotation that keeps each valid reference with its whole static set passes `cfg_check_w` with the wide closure values `w` (`cfg_check_m` if `w` is empty). |
| `thm_w0301_no_ub_m` | Then no run of the CFG has UB, from each start state with a B1 state that selects the start state of the checker (`sel`). |

`ex_join_single_facts_fail` shows that no single-group map fits a join of
`&a` and `&b` (so L2 cannot state it), and `ex_join_multi_hypotheses` shows
that the join meets each hypothesis of `thm_w0301_no_ub_m`. The minimality
and exactness theorems of L2 (`thm_model_invalid_contains_lfp`,
`thm_dataflow_exact`) are not repeated for sets.
## L-sum. The summary check and the callee effect (`src/summary_link.rs`)

Each B-theorem models a call as `callee_effect`: the callee changes only what
its mutable arguments own. `modular_soundness` (`proofs/borrowing/src/modular.rs`)
proves this for a checked body whose mutable targets come from parameters
that the caller flags mutable or from own locals of the body (`body_ok`). The
summary check (`crates/weft-verified/src/summary_check.rs`) checks the code
that runs: each `mutates_at`, `lends_mut` and `performs_at` footprint place of
a body whose root is a root of the interface is `within` a `muts` place of
the published summary with the same root; a `lends_mut` place can also be
within a place that the body gives to code that a caller applies (`lends`,
`Run::args`, `Run::held_by_arg`, `frame_held`); and a perform row can also
name an effect of the row (`summary_gaps`, result `None` exactly when
`spec_summary_covers`).

| Theorem | Statement |
| --- | --- |
| `lemma_row_mut` | A mutable target with a parameter origin and a row of that root (no effect, not a lend) that the summary covers has a `muts` place with its root, so `sum_flags` flags its parameter mutable. An own local needs no row. |
| `thm_summary_callee_effect` | If the checker accepts the body (`cfg_check`), the origins follow the CFG (`org_flow`), each mutable target is an own local or has a row with the root of its parameter, and each `Free` frees an own local (`targets_in_rows`), the check passes (`spec_summary_covers`), and the caller flags each parameter with a `muts` place mutable (`sum_flags`), then each state of each run of the body is a `callee_effect` of the arguments. |
| `ex_summary_covers_not_vacuous` | Vacuity guard: a row `p.f` is covered by `muts` place `p` and not by a place of another root; the covered row gives a mutable parameter. |

The hypotheses `targets_in_rows` (the fact generator gives a `mutates_at`
row for each write and each mutable argument through a parameter, with the
root of that parameter; a `Dead` ends only a local of the body) and
`sum_flags` (the call template gives `call_mut` for each `muts` place) are
statements about code that is not Verus code. They stay tested. The check
does not cover the summaries of closure bodies (`summarize::closure`), and
the rows of a perform through a local handler use the `footprint` facts of
the body only.

## L3. Lifecycle (`src/lifecycle_link.rs`)

The interpreter keeps one exec record per continuation (`Continuation`) and
per linear value (`Linear`). The effects model keeps a `Kont` record per
continuation and a `Res` record per linear resource.

`Continuation` and `Linear` are not `Copy` and not `Clone`, and they are
`non_exhaustive`. So the interpreter makes a record only with `new` (a
perform, an acquire, a spawn) or with `Continuation::fork_multi` (a copy of a
clause frame in a `multi` resume, `fork_linked`). Each operation on a record
takes `&mut self` (`&self` for `fork_multi`). The fields stay `pub`, because
Verus does not let the specs of a public function read a private field.
Thus the interpreter could still write a field. It does not, but no check
finds a write.

### The relations

`kont_rel` requires the same mode (`multi`) in each state:

| Exec state | Model record (`kont_rel`) |
| --- | --- |
| `Fresh` | `used == false`, or `multi` (another copy used the shared record) |
| `Resumed` | `used` (since L4 the model marks a `multi` record used at its first resume) |
| `Dropped` | `used` (since L4 the model drops a fresh `multi` record too) |

`lin_rel` maps `Live`, `Consumed` and `Aborted` to the same model states, and
requires the same `on abort` flag.

### Theorems

Each function calls one exec operation. Its proof uses only the postcondition
of that operation. Each model step is the model function itself.

| Function | Exec operation | Statement |
| --- | --- | --- |
| `perform_linked` | `Continuation::new` | `do_perform` adds a model record. The new exec record and that record satisfy `kont_rel`. |
| `resume_linked` | `resume` | A success is the model step `step_resume`, and the records stay related. If the model state is `err_resume_used`, the exec resume fails and does not change the record. Before a drop, the exec succeeds exactly when the model allows the resume. After a drop, the exec resume fails. |
| `return_linked` | `drop_now` at a clause return | The step is `step_return`, and the records stay related. The exec aborts when the model sends the captured frames to the unwinder; for a `once` continuation, exactly then. |
| `end_linked` | `end` after a drop | The model record does not change. The exec record is `Dropped`, and the records stay related. |
| `exit_linked` | `exit_clause` at a clause return (`drop_now`, then `end`) | The step is `step_return`, as for `return_linked`, and the records stay related. The exec record is `Dropped` after it, so each later exec resume fails (rule R-LATE). |
| `unwind_drop_linked` | `drop_now` in the unwinder | If the model drops (`holds_fresh`), the exec aborts and the step is `step_unwind_drop`. Else the records stay related. |
| `acquire_linked` | `Linear::new` | `do_acquire` adds a model resource. The new exec record and that resource satisfy `lin_rel`. The interpreter gives the `on abort` flag of the type. |
| `consume_linked` | `consume` | A success is the model step `step_consume`. If the model state is `err_consumed_twice`, the exec consume fails and does not change the record. |
| `move_linked` | none (the record moves with the value) | A call that moves linear values (`Call { moves }`) does not change the resource table. The value in slot `j` of the callee is the value of the moved slot `moves[j]`, and `lin_rel` holds for it again. |
| `fork_linked` | `fork_multi` | The model step resumes a `multi` continuation (`multi_resume`). Then `do_resume` does not change the model records of the other continuations. A fork is equal to the original record, and it relates to the same model record after the step. A fresh `once` original record is a `fresh_once` model record. If the step copies a frame that holds that record (`copied_holds`), two frames hold the shared fresh record after the step (no error since L4; E5 proves that no copy can resume it in a checked program). |
| `consume_fault_linked` | `consume_or_fault` | As `consume_linked`, and a fault is exactly `err_consumed_twice`. The fault `Twice` is a `Consumed` resource, and `AfterAbort` is an `Aborted` resource. |
| `unwind_linked` | `unwind` | The unwinder takes the highest slot of the top pending frame (`max_slot`, a static order since track P stage P6). The exec runs `on abort` exactly when the model resource is live and has `on abort`. Then the step is `step_unwind_abort`. For a live value with no `on abort`, the exec unwind fails, and the model state is `err_no_on_abort`. For a value that is not live, the exec does not run `on abort`, and the model state is `err_unwind_dead`. |

Each function requires the relation and gives it again after a model step.
Thus the relations hold along each sequence of these operations, while each
exec operation is a model step. The link has no separate theorem for whole
sequences.

For `once` continuations and for linear values, each exec transition is a
model transition. The exec API refuses each transition into the model
errors `err_resume_used`, `err_consumed_twice`, `err_no_on_abort` and
`err_unwind_dead`. For `multi` continuations, see the differences below.

### Differences

The link states these differences in the theorems. It does not hide them.

* Since track P stage L4, `drop_now` on a fresh `multi` continuation is a
  model step: the model drops a fresh `multi` continuation too, and sends
  its frames to the unwinder (`ex_multi_drop`). P7 had this as a difference.
* After a drop, the exec record is `Dropped`, and an exec resume fails. The
  model record is used, and the model allows a resume of a used `multi`
  record (`ex_multi_dropped_resume`). For copies of a frame, `fork_linked`
  closes this difference. A resume of a `multi` continuation copies its frames
  (`crates/weft-interp/src/machine/effects.rs`, `copy_frames`), and gives
  each copy of a `Clause` frame a new record from `fork_multi`. In the
  model, all copies share one record. Each fork relates to that record, and
  a step on one fork does not change another fork. So one copy can return
  without a resume, and another copy can then resume its own fork where the
  model allows it (`ex_multi_fork_resume`,
  `crates/weft-interp/tests/programs/multi_nested_drop.wf`). The exec resume
  still fails for the one record that the drop ended. Its clause frame is
  gone after the drop, so only a closure that left the clause can resume it
  (W0313, W0314). The link does not prove that the interpreter gives each
  `Clause` frame its own record.
* A fork of a fresh `once` record: the model shares the record between the
  copies (`ex_fork_once_shared`). Before L4 the model state after the copy
  step was `err_dup`. E5 proves that in a checked program no copy can resume
  the shared record (the multi rule with `k`). A drop of the record by one
  copy aborts its frames once in the model. A drop by another copy does
  nothing in the model, but in exec each fork is its own record, and the
  interpreter aborts each copy of the frames. E5 gives that those frames hold
  no linear value. The link does not prove this consequence. The interpreter
  also forks the records of clause frames in the frames of nested
  continuations. The model does not copy those frames. For them,
  `fork_linked` gives the relation only.
* When the clause of a continuation ends (a return, an unwind, or a drop of
  frames that do not run), the interpreter ends the exec record with `end`
  (`end_linked`). The record is then `Dropped`, and an exec resume fails. The
  model has no step there: the model record does not change, and for a
  `multi` record the model allows a resume. The checker keeps a closure that
  resumes inside its clause (W0313, W0314), so a checked program does not
  resume an ended record. The exec fault catches the rest.

## L4-tasks. W0405 (`src/tasks_link.rs`)

`rules.rs::tasks` computes W0405 for each task with
`task_conflict::task_conflicts` (`crates/weft-verified`): `active` is the
`propagate` fixpoint with `gen` = the `spawned_at` nodes and `kill` = the
`joined_at` nodes, and each active node gets its first conflict. The task model
(`proofs/borrowing/src/tasks_cfg.rs`, B4+) proves `task_soundness_spawn` for
each set `act` that is closed under the rules of `active` and on which the
access rule `w0405` holds.

| Theorem | Statement |
| --- | --- |
| `lemma_act_closed` | The least fixpoint of `active` on a B1 CFG is closed (`act_closed`). |
| `lemma_overlap_gsteps`, `lemma_core_ov_sound` | Two model groups that overlap give `gsteps` places with the same root and `spec_overlaps`. So the core comparison meets `ov_sound`. |
| `thm_w0405_model` | If no node of the least fixpoint has a conflict (`no_conflict`), `tfacts_ok` and `ov_sound` hold, then `w0405` holds on the least fixpoint. |
| `w0405_check` | The exec call of `task_conflicts`: if its result has no conflict, then `act_closed` and `w0405` hold on the least fixpoint. The proof uses only the postcondition of `task_conflicts`. |
| `thm_w0405_no_race` | With `task_soundness_spawn`: if the checker finds no conflict, and the model accepts the parent (with `spawn_kill`) and the task, then no run has UB, and the pending steps of the parent and the task do not race. |

### Hypotheses

* `tfacts_ok`: the places of `reads_at` and `mutates_at` of each parent node
  cover the groups that the model instruction accesses and writes, and
  `task_writes` and `task_reads` cover the writes and the accesses of the
  child CFG (with the model group of each place, `pl`). No proof shows that
  sema gives these facts; the corpus and the race oracle test them.
* `ov_sound`: the overlap function is true on each pair of places whose
  groups overlap. `lemma_core_ov_sound` proves this for the core comparison.
  `lemma_w0301_ov_sound` (L1b) proves it for `W0301::overlaps`, the overlap
  of `Ctx::overlaps` with the wildcard rules, if the model groups are inside
  the places (`groups_ok`).
* `cfg_check` of the parent and of the child, `spawn_start`, and
  `spawn_kill` (the spawn is a mutation of the task writes for W0301). L2
  links W0301 on the CFG, but no theorem links the spawn mutation.
* The model has one instance of the task (a spawn node waits while the task
  runs), no `Free` instruction and no `lends_mut`. The conflicts of frees and
  lent places are extra conflicts of the checker: they only reject more.
* The link has no vacuity guard with concrete facts. The vacuity guard of the
  model is `example_spawn_applies` in `proofs/borrowing`.

## L4. The effects fragment (`src/eff_link.rs`)

`crates/weft-verified/src/eff_embed.rs` has a mirror of the effects fragment
of a program (`EffProg`, with the view `VProg`) and the exec check
`eff_check`. A block of the mirror has a signature and nodes. A node has one
instruction (`Acquire`, `Consume`, `Call`, `Handle`, `Perform`, `Resume`,
`Capture`, `Return`), its successors and an annotation: `env`, `lin` (for each slot,
`None` or the `on abort` flag) and `k`. The postcondition of `eff_check`: the
result is `Ok` exactly when `spec_eff_ok` holds (a stricter check does not
verify). `spec_eff_ok` is the rules of the
effects checker (`proofs/effects/src/checker.rs`) on the mirror: the rules of
each instruction, `post`, and the flow of each CFG edge.

`embed_eff` makes a model program. Node `i` of a block is at pc `2i + 1`, and
the `goto` to its successors is at pc `2i + 2`. Pc 0 is `goto 1` (an edge from
the entry can drop `k`), and the last pc is `return` (dead code). A block whose
node 0 is `resume` (`v_resume_first`) has the `resume` at pc 0 and `goto 2` at
pc 1: so the model code of a clause of a near handler starts with `resume`, as
the near rule of the model needs (`near_clauses`). The `resume` needs `k`, so
the edge from the entry drops nothing there (`lemma_rf_entry`). An edge to node 0 of
such a block goes to pc 0, so a loop back to node 0 runs the `resume` again
(`lemma_edge_target`: each edge goes to the instruction of its successor). `e_ann` makes
the model annotation from the annotation of the mirror.

| Theorem | Statement |
| --- | --- |
| `lemma_instr`, `lemma_post`, `lemma_flows`, `lemma_entry` | Each rule of the mirror gives the rule of the model on the embedding. |
| `lemma_ann_ok` | `e_ann` keeps `ann_ok` for each block. |
| `lemma_eff_check` | `spec_eff_ok(p)` gives `check(embed_eff(p))`. |
| `thm_eff_sound` | Thus no execution of `embed_eff(p)` reaches an error state, and each state is final or has a next state (`soundness`, `no_stuck`). E2, E3 and E5 need only `check` and hold too. |

Vacuity guards (`src/eff_examples.rs`): `ex_probe_ok` (the mirror of the
probe of `proofs/effects/src/dead_copy.rs`: a clause of a `once` operation
performs a `multi` operation with a dead continuation; it keeps the rules, and
its embedding is a checked program) and `ex_twin_rejected` (the twin resumes
after the `multi` operation; no annotation keeps the rules). The unit tests of
`eff_embed` run `eff_check` on the same probe and twin.
Plan stage F16 adds `ex_capture_ok` (a clause gives its `once` continuation
to a value: `capture ; return`; it keeps the rules, and its embedding is a
checked program) and `ex_capture_after_resume_rejected` (a `capture` after a
`resume` of a `once` continuation; no annotation keeps the rules).

Limits: the glue `crates/weft-sema/src/factgen/eff_embed.rs` makes the
mirror of each body from the facts (`lin` from `live_linear`, `k` from
`live_in` and `moved` of the continuation, the CFG from `cfg_edge`), and the
corpus test `crates/weft-check/tests/eff_embed.rs` runs `eff_check` on each
body in the fragment (`docs/plan/core-ir.md`, L4 part 3 as built): 0
disagreements, 4191 bodies accepted. The glue is not proved: that W0601,
W0602, W0501 and W0503 give a mirror that passes `eff_check` is tested on
the corpus, not proved. Tasks, local handlers that stop an abort and partial
moves were out of the fragment at L4; later stages add them (`docs/plan/core-ir.md`). Since the effects glue validation, a mirror that passes `eff_check` and the
verified `eff_refines` gives W0601, W0602 and W0501 on the facts of the checker
(L4-glue); W0503 stays tested only.

A `Handle` of the mirror moves linear values into its body (`moves`), as a
`Call` does: `v_handle_ok` needs one live slot with the flag of each linear
parameter of the body and no duplicates, and `v_post` removes the moved slots
(`remove_moves` in the exec code). `lemma_post` and `lemma_instr` link these
rules to the `Handle` rules of the extended effects model, so `thm_eff_sound`
covers a handled body that holds linear values and a clause that stops the
abort (`docs/plan/core-ir.md`, "Effects model: handlers that stop an abort as
built").

## L4-glue. Translation validation of the effects mirror (`src/eff_refine_link.rs`)

Track P, "Effects glue validation as built" (`docs/plan/core-ir.md` 6). The glue
`weft_sema::factgen::eff_embed` makes the mirror of L4 from the facts. No proof
shows that the glue is correct. So `weft_check::proof` runs the verified check
`eff_refine::eff_refines` on each mirror that passes `eff_check`. Its input is the
facts mirror of the flow analyses (`FlowFacts`): the checker computes W0601 and W0602
on it with `flows_linear::linear_violations`, and W0501 with
`flows_moves::moves_violations`, whose postconditions are exact. The map
(`EffRefinement`) gives the chain of mirror nodes of each node of the body, the slot
of each linear variable in each frame, and the continuations. `eff_refines` computes
`live_linear` and `moved` with `propagate` and gives true only when
`spec_eff_refines` holds (see `crates/weft-verified/README.md`).

| Theorem | Statement |
| --- | --- |
| `thm_eff_refines_sound` | If `spec_eff_refines` and `spec_eff_ok` hold, no node of the body has `unconsumed`, `overwritten` (W0601), `abort_unhandled` (W0602, both rules) or, for a continuation, `use_after_move` (W0501) on the facts: the relations of `spec/weft.dl` that the checker computes. |
| `thm_eff_body_sound` | With `spec_eff_rest` (the check `eff_rest` of the nodes in no body): no node of the body and no node in no body has `unconsumed`, `overwritten` or `abort_unhandled`; no node in no body has `use_after_move` or `live_across_multi`, and no node of the body has `use_after_move` for a continuation. |
| `thm_eff_moves_sound` | With `spec_eff_moves` (the check `eff_moves` on the facts at the nodes of the body) and `spec_eff_rest`: no node of the body and no node in no body has `use_after_move` (W0302, W0501, W0502) or `live_across_multi` (W0503), for each variable. A check of the spec rules on the facts, not a proof on the model. |
| `thm_glue_effects` | With `thm_eff_sound`: if the mirror passes `eff_check` and `eff_refines`, the body passes `eff_moves` and the component passes `eff_rest`, the facts of the checker have no W0601, W0602, W0501, W0302, W0502 or W0503 error in the body or at a node in no body, and no run of the embedding reaches an error state or gets stuck. |
| `ex_eff_refines_not_vacuous` | Vacuity guard: a body with a live linear value passes `spec_eff_refines`; the mirror that forgets the value does not. |
| `ex_eff_moves_not_vacuous` | Vacuity guard: of three nodes in a line, the body of node 1 passes `spec_eff_moves`; the body of node 2 (a use after move) and the body of node 0 (a `once` value live across `multi`) do not. |

The lemmas `lemma_chain_lin` and `lemma_chain_k` follow a chain: each edge of the
mirror copies the linear state (`v_flows`), an `Acquire` of a live slot breaks a rule,
and `k` never comes back. So the rule of the node that the check found fails.

Two rules read the facts, not the model: `unconsumed` (the model has no scope end; a
value that it keeps live after its scope is an error only at a `return`), and the
values with no slot in the frame of the node (the result of the body, a value of the
frame around a handled body, a value that an abort path makes live into a `Landing`).
In the corpus these are 143 of the 2654 pairs `live_linear(v, n)` at the nodes of the
accepted bodies.

The glue puts some nodes in no island (a `Copy` node, a node of an abort path, the
`held` nodes of the summary of a generic callee), so no mirror has them. The check
`eff_refine::eff_rest` computes the errors at these nodes directly on the facts, with
`linear_violations`, `moves_violations` and `multi_violations`. In the corpus, 13
bodies (programs 81, 125 and 226) have an error of the checker at such a node; they are
outside. `flow_wf` decides `spec_flow_wf`, the precondition of the checks, before they
run.

The copies of a `multi` resume (`docs/plan/core-ir.md` 6, "Copies of a `multi` resume
on the effects mirror as built"): the copy of the code after a `handle` (`ROW`) is a
copy, not an abort path, and a binding at a `Copy` node is not a fact of another body
when a node of the body can copy its frames. The glue keeps such a body only if the
mirror passes `eff_check`; `eff_refines`, `eff_rest` and `eff_moves_rest` check it as
any other mirror, so L4 applies with no new theorem. In the corpus, 5419 of 5466 bodies
are in the effects fragment (5207 accepted, 212 rejected). The guard keeps
`63_suspension` `at_resume_clause` body 1 out: the mirror finds a W0503 there. The
checker now gives that W0503 too (`multi_at` of a `resume` whose run a later run of a
waiting clause copies), so the body is correctly refused.

W0302, W0502 and W0503 of the values that the model does not decide (see
L4-tokens below: the values with no slot in the frame of the node, and
`live_across_multi` of a continuation) are not decided on the mirror. The certificate
checks them on the facts: `eff_refine::eff_moves_rest` gives `spec_eff_moves_rest`
exactly (no `use_after_move` and no `live_across_multi` at a node of the body, for
these pairs only), with the verified analyses of the checker. `thm_eff_moves_sound`
(with the older `eff_moves`, which checks all pairs) gives the absence of these spec
relations; it is not a proof on the model. Not validated: the facts against the IR.

## L4-tokens. W0302, W0502 and W0503 on the effects model (`src/affine_link.rs`)

Track P, "W0302, W0502 and W0503 on the effects model as built" and "W0302, W0502
and W0503 of the other values on the effects model as built" (`docs/plan/core-ir.md`
6). The model has linear values only. The glue gives an affine value or a `once`
value (not linear, not a continuation, with all its facts in the root frame of the
body) a slot of the mirror: a token, a linear value of the model with `on abort`
(`proofs/effects/src/affine.rs` has the encoding and `affine_safety`). A move, a run
or a drop is a `Consume`. A use that keeps the value is a `Consume` and an `Acquire`.
A `many` token is consumed before a suspension point that can copy the frame and
acquired again after it; a `once` token stays, so the copies share it. A linear value
has a slot of its frame; a use that the node does not end is a `Consume` and an
`Acquire` of the slot too.

The validation checks these rules at each node `n` of the body:

* `spec_tok_ok`, for each token `v`: the slot is live at the first node of the chain
  exactly when `spec_tok(v, n)` holds (`uses(v, n)`, or `live_out(v, n)` and `n` does
  not give `v` a new value; and not `moved(v, n)`); if `n` uses `v`, the chain has a
  `Consume` of the slot with that state; if `v` is a `once` value and `n` is a
  `multi` node that no local handler spares, the chain has a suspension point that
  can copy the frame, with the slot live there exactly when `spec_held(v, n)` holds
  (`v` is live after `n`, or a live reference points into `v`, or an argument of `n`
  points into `v`).
* `spec_lin_use_ok`, for each linear value `v` with a slot of the frame of `n` (and
  that no abort path makes live into `n`): if `n` uses `v` and the slot is live at the
  first node or `v` is moved, then a live slot means that `v` is not moved, and the
  chain has a node that takes the value out of the slot (a `Consume`, or a call or a
  `handle` that moves it) with the state of the first node.
* `spec_lin_copy_ok`, for each such linear value that is `once` or `!Move`: at a
  `multi` node that no local handler spares, with `spec_held(v, n)`, the chain has a
  suspension point that can copy the frame with the slot live. The glue puts a call
  stub of a `multi` operation at the start of the chain for it.

The validation computes `spec_held` with the pairs of `live_across_multi` of the
checker (`eff_refine::lemma_held`), so `eff_refines` takes the `MovesMulti` of
`moves_multi`.

| Theorem | Statement |
| --- | --- |
| `thm_tok_use_sound` | With `spec_eff_refines` and `spec_eff_ok`: no node of the body has `use_after_move(v, n)` (W0302, W0502) for a variable `v` with a token. The `Consume` of the use needs a live slot; the slot is live only when the value is not moved. |
| `thm_tok_copy_sound` | With `spec_eff_refines` and `spec_eff_ok`: no node of the body has `live_across_multi(v, n)` (W0503, all three rules) for a variable that the model decides (`spec_lam_on_model`: a token, or a linear value with a slot). Each rule gives `spec_held`, so the slot is live at the copy point, and the multi rule of the model rejects it. No hypothesis on the moves of `v`; the node can give `v` a new value. |
| `thm_lin_use_sound` | With `spec_eff_refines` and `spec_eff_ok`: no node of the body has `use_after_move(v, n)` (W0302, W0502) for a linear value with a slot of the frame of `n`. |
| `thm_eff_moves_model` | `spec_eff_refines`, `spec_eff_ok` and `spec_eff_moves_rest` (the check on the facts of the pairs that the model does not decide) give `spec_eff_moves`. |
| `thm_glue_tokens` | With the hypotheses of `thm_glue_effects` and `spec_eff_moves_rest`: `spec_eff_moves`, the results of `thm_glue_effects` on the facts of the checker, and in each run of the embedding of the mirror each `Consume` finds a live value in its slot. |
| `ex_tok_not_vacuous` | Vacuity guard: a body of two nodes with a token passes the validation with the slot live; the mirror with the slot empty does not. |
| `ex_lin_use_not_vacuous` | Vacuity guard: the facts of `rollback(tx); rollback(tx)` and the mirror with the second use pass the validation and fail the model; without the use (an `Acquire` in place of the `Consume`), the validation fails. |
| `ex_held_not_vacuous` | Vacuity guard: a reference into a `!Move` value that is live after a `multi` node holds the token at the copy; the chain with the token empty there fails the validation. |

In the corpus (`crates/weft-check/tests/eff_embed.rs`), 1381 uses of affine values and
`once` values at the nodes of the accepted bodies have a token, and 48 are checked on
the facts only; 670 uses of linear values have a slot, and 79 are checked on the facts
only. All 61 bodies that the check on the facts rejected before the tokens are now
rejected by `eff_check` on the mirror (a proof on the model): "the facts have a use
after move or a value live across `multi`" is 0 (`EFF_MOVES_FAILS`).

Not on the model (the certificate checks them on the facts with `eff_moves_rest`):
the values with no slot in the frame of the node (a value with a fact in a frame of a
handled body or of a closure that is not a linear value of that frame, a value that an
edge of the mirror cannot carry, the result of a body, a linear value that an abort
path makes live into the node), and `live_across_multi` of a continuation. The nodes
in no body are checked with `eff_rest`.

## L5. The effect rows (`src/rows_link.rs`)

`crates/weft-verified/src/eff_rows.rs` has the row checks that the checker
runs (`crates/weft-check/src/rules.rs`): `row_outside` for W0702 (the row is
`declared_effect`, the performs are `escapes_at`) and W0705 (one call for each
key `(P, I)`: the row is `param_effect` or `flow_effect`, the performs are
`fn_arg_effect` or `fn_flow_effect`), and `started_check` for W0805 and W0803
(the row of the runtime: the standard effects, or no effect with no runtime).
The checker gives each effect identity a number. The postconditions are
exact: the result of `row_outside` is `spec_outside` (the indexes of the
performs whose effect is not in the row, in their order), and it is empty
exactly when `spec_row_ok(row, performs)` holds. The results of
`started_check` are `spec_unhandled` and `spec_embedded`, and both are empty
exactly when `spec_row_ok(spec_runtime_row(std, no_runtime), performs)` holds.

`rows_mirror(row, performs, ne)` is a mirror of the unit in the form of L4
(`VProg`). Blocks `0 .. n` are a harness: block `i` handles `row[i]` around
block `i + 1`, so the unit (block `n`) has one capability for each effect of
the row. The unit performs each effect of `performs` through the capability
of that effect, or through the capability `n` (none) if the row does not hold
it. Each clause resumes and returns. Each effect has one `once` operation.

| Theorem | Statement |
| --- | --- |
| `lemma_rows_mirror` | `spec_eff_ok(rows_mirror(row, performs, ne))` holds exactly when `spec_row_ok(row, performs)` holds (each effect of the row is below `ne`). |
| `thm_rows_sound` | If `spec_row_ok` holds, no execution of `embed_eff` of the mirror reaches an error state; E1: no state is `err_unhandled` or `err_malformed`; E4: no state is `err_dead_cap`, and each perform goes to the one handler that made its capability. |
| `thm_w0702_sound` | An empty result of `row_outside` gives `spec_row_ok` and a mirror that keeps the rules (W0702, W0705). |
| `thm_started_sound` | Empty results of `started_check` (no W0805, no W0803) give `spec_row_ok` for the row of the runtime and a mirror that keeps the rules. |

Vacuity guards: `ex_rows_ok` (a unit with two effects in its row and three
performs keeps the rules), `ex_rows_rejected` (a perform of an effect out of
the row: the mirror does not keep the rules), `ex_started` (`main` performs a
standard effect: rejected with no runtime, accepted with a runtime).

Limits: the mirror has only the performs that leave the unit, not its CFG,
its local handlers or its linear values (L4 has those). The facts that give
the performs and the rows come from the fact generator, which is not
verified: `escapes_at` (with the made-site rule of a closure,
`frames::made_site_dests`, and the per-operation clause runs,
`frames::call_row_ops`, whose models are `proofs/effects/src/made_site.rs`
and `per_op.rs`), `declared_effect` and `param_effect` (closed under
implication by the type pass). L5 part 2 (below) verifies the decision core
of the made-site rule, of the clause runs per operation and of W0313, and
links them to `made_site.rs`, `per_op.rs` and rule (d). W0504 (the type pass)
is linked to the mode `Fail` of the model (below).


## L5 part 2. The decision core of the facts (`src/sites_link.rs`, `src/escape_link.rs`)

`crates/weft-verified/src/eff_sites.rs` has the parts of the fact generator
that decide the destinations of a run of a function value and the clauses
that a call runs. `weft-sema` calls them in place of its old loops:

| Exec function | Caller | Exact postcondition |
| --- | --- | --- |
| `resolve_chain(c, from)` | `frames::resolve_all` (which builds the chain rows `EnvRow { adds, handler }`) | `out@ == spec_resolve(c@, from)`: the handler of each environment that adds the effect, up to the first one that adds it with no handler. `lemma_resolve_member`: the members are `spec_in_resolve`. |
| `made_site_core(run, made, old)` | `frames::made_site_dests` | `None` exactly when `made` is empty or an index is not on the run chain; else `h` is in the result exactly when `old` holds `h` and `spec_resolve(run, made[k])` holds `h` for some `k` (`spec_made_dest`). |
| `pass_ops(sub, handled, serve)` | `frames::fn_ops_walk` (the walk of `call_row_ops`) | `None` exactly when an operation goes out through a capture; else the operations that the handler passes on, in their order (`spec_pass_upto`). |
| `kept_clauses(ops, known, w)` | `clause::call_op_clauses` | Entry `i` is `spec_kept(known, w, ops[i])`: no walk set, or the walk set holds the operation. |

`crates/weft-verified/src/eff_escape.rs` has `first_escape(own)`, the
decision of W0313 for a capability (`analysis::clause` calls it): `None`
exactly when no carrier escapes (`spec_no_escape`), else the first carrier
that escapes. The carriers are the value of the `handle`, a local of the
site and a heap slot, in this order.

`sites_link.rs` embeds a chain row for effect `e` as the model environment
that adds `{e}` (or nothing) with the same handler (`env_e`, `chain_m`).

| Theorem | Statement |
| --- | --- |
| `lemma_resolve_model` | `spec_resolve(c, from)` holds `h` exactly when `in_resolve_all(chain_m(c, from, e), e, h)` of `made_site.rs` holds. |
| `thm_made_site_sound` | The handler that a run of a value made at `made[k]` reaches (`reach_from`, any set of live handlers) is in `spec_made_dest` if `old` holds it (`lemma_made_site_sound`). |
| `thm_made_site_inner` | With unique handler ids on the run chain, a handler at an index inside each made environment is not in `spec_made_dest`, and no run of a made value reaches it (`lemma_inner_not_dest`). |
| `thm_pass_step` | If `serve` gives the operations that the handler passes on (`passes`), the set of `pass_ops` is `ops_set(sub) ∩ passes`: the step of `ops_at`. |
| `thm_kept_reached` | If the walk set holds each operation that the callee performs, `kept_clauses` keeps the clause of each such operation (`lemma_filter_keeps_reached`). |
| `thm_recursive_kept` | If the walk set holds `base`, the filter keeps the clause of each operation of `ops_at(base, passes, d)` (`lemma_recursive_call_sound`): the skip of a recursive call loses no clause. |

`escape_link.rs` builds `esc_mirror(own)`: `main` handles effect 0 around
the handled body; the body performs through the new capability and returns
it if a carrier escapes; the clause resumes.

| Theorem | Statement |
| --- | --- |
| `lemma_esc_mirror` | `spec_eff_ok(esc_mirror(own))` holds exactly when `spec_no_escape(own)` holds (rule d: a handled body cannot return its own capability). |
| `thm_escape_sound` | If no carrier escapes, no execution of `embed_eff` of the mirror reaches an error state, and E1 and E4 hold. |
| `thm_w0313_sound` | A result `None` of `first_escape` (no W0313) gives a mirror that keeps the rules. |

Vacuity guards: `ex_made_site` (an inner handler is no destination, an
outer one is, and the old destinations filter), `ex_pass_kept` (a served
operation stops, a passed one goes on and its clause runs), `ex_escape` (no
escape: accepted; a local keeps the closure: rejected).

Limits: the inputs of the verified cores are not verified: the made
environments (`made_envs`, `arg_made`), the old destinations (`run_dests`,
`henv_unknown`), the serving of an operation (`clause::serving_path`), the
rest of the walk of `call_row_ops` (which bodies and calls it visits, and
the skip of a recursive call), the carriers of W0313 (`performs_cap`,
`behind_fns`) and the escapes `Given` and `Kont`. The model of the made-site
rule needs the chain of a made environment to be a suffix of the run chain:
the glue gives the index of the environment on the run chain, and the
chains of capability environments form a tree.

## W0504: the mode with no continuation (`src/eff_link.rs`)

The effects model has a third mode, `Mode::Fail` (a `fail`-like operation):
its clause has no continuation. The machine has no `resume` step there, and a
`resume` there is the error state `err_resume_fail`. The checker rejects it,
and E1 to E5, `soundness` and `no_stuck` hold with the mode
(`proofs/effects/src/fail.rs` has the vacuity guards). The mirror has
`OpMode { Once, Multi, Fail }`; `mode_of` maps it to the model modes. The
exec `resume_allowed(kmode)` (exact: `v_resume_allowed`, a clause whose mode
is not `Fail`) is the rule of `resume` in `eff_check`, and
`rejected_uses(mode, uses)` (exact: all uses for `Fail`, else none) is the
decision of W0504 in the type pass (`Tc::cont_use`).

| Theorem | Statement |
| --- | --- |
| `thm_w0504_hyp` | If each `resume` node of each block is a use, and `rejected_uses` rejects no use of each block, no state of `embed_eff(p)` (reachable or not) is `err_resume_fail`: the hypothesis of the model for the mode `Fail`. |
| `lemma_eff_ok_w0504` | A mirror that keeps the rules passes the decision at each `resume` node (the same `resume_allowed`). |

The lifecycle link (`resume_linked`, `multi_resume`) states that the
resume is not in a clause of `fail`: the type pass rejects it, so the
interpreter does not run it.

Limits: the uses that the type pass gives to `rejected_uses` and the
`resume` nodes of the mirror (from `resumes_at` of the facts) come from two
unverified producers; `thm_w0504_hyp` needs each `resume` node to be a use.
W0504 keeps a property of the types too (the code after a failure has no
value to go on with); the model gives the operational part.
## Examples (`src/examples.rs`)

| Example | What it shows |
| --- | --- |
| `ex_push_kills_element_refs` | Rule 3 and the model agree on `mut(world.entities)` and `&world.entities[]`. The typed hypotheses hold. |
| `ex_split_alias_not_in_model` | Gap witness: rule 3 kills a reference into `v[j..]` after `mut(v[..i])`. The plain embedding gives no model kill. `alias_exact` is false. |
| `ex_split_coarse` | The coarse model kills both `v[j..]` (another split) and `v[i..]` (the other side). Rule 3 kills only the first. Both pairs meet the hypotheses of `thm_split_exact_typed`. |
| `ex_rule3_layout_applies` | Vacuity guard: a run of the B3 example `en_ok` meets each hypothesis of `thm_rule3_layout_sound_from_start`, for each decoding that keeps the stability. Its mutable call kills a reference. |
| `ex_rule3_layout_rejects` | The B3 checker with rule 3 rejects `en_bad`. |
| `ex_accepted` | Vacuity guard. A CFG has a borrow, a child reference, a mutating call and a read. It meets the static hypotheses of `thm_w0301_no_ub` (`facts_ok`, `w0301_ok`, `bound_before_use`). |
| `ex_accepted_run` | Vacuity guard: a concrete run of that CFG up to the call meets the run hypotheses (`inv` at the start and `is_cfg_trace`). The theorem then shows that the call gets no dangling argument. |
| `ex_loop_accepted` | Vacuity guard with a back edge. A call in a loop invalidates `e`. A rebind of `e` at the loop head stops the propagation. The CFG meets the static hypotheses. |
| `ex_rejected` | W0301 rejects a read of the child reference after the call. No model annotation with the static groups passes `cfg_check`. |
| `ex_gen_and_kill` | Gap witness for `no_gen_kill` (see "Which direction"). |
| `ex_ir_in_form` | Vacuity guard for the `in` form: a mirror with a `CallRet` that mutates the group above its result argument, its `Ret` node and a read of the result passes `spec_embed_ok`, `spec_bound_ok` and the checker, and the call kills the argument. |
| `ex_join_single_facts_fail` | Gap witness for L2: no static map with one group for each reference fits a join of `&a` and `&b`. |
| `ex_join_multi_hypotheses` | Vacuity guard for L2-multi: the join of `&a` and `&b` with a read after it meets each hypothesis of `thm_w0301_no_ub_m`. |
| `ex_embed_ok_not_vacuous` | Vacuity guard for L2-IR: a mirror with one `Nop` passes `spec_embed_ok` and `spec_bound_ok`; a mirror whose checker facts miss the use of a `Read` does not. |
| `ex_double_resume` | A second exec resume of a `once` continuation fails where the model state is `err_resume_used`. |
| `ex_once_drop`, `ex_multi_drop` | The abort at a clause return, for `once` and for `multi` (a model step for both since L4). |
| `ex_multi_dropped_resume` | Gap witness: an exec resume after the `multi` abort fails, and the model allows a resume of the used record. |
| `ex_multi_fork_resume` | Two forks of one `multi` record: one aborts at a return, the other then resumes. The model allows the resume, and the exec resume succeeds. |
| `ex_fork_once_shared` | Vacuity guard for the copy clause of `fork_linked`: a fork of a fresh `once` record, and after the copy step two frames hold the shared record. |
| `ex_consume_after_abort` | Vacuity guard for `consume_fault_linked`: a consume after `on abort` gives `AfterAbort`, and the model state is `err_consumed_twice`. |
| `ex_consume_twice` | Vacuity guard for `Linear`: acquire and consume are the model steps. A consume from a duplicated frame fails where the model state is `err_consumed_twice`. |
| `ex_unwind_once` | The unwinder runs `on abort` once (`step_unwind_abort`). A duplicated pending frame then finds a dead value (`err_unwind_dead`), and the exec unwind does not run `on abort` again. |
| `ex_unwind_no_on_abort` | Vacuity guard for E3: the unwinder finds a live value with no `on abort` (`err_no_on_abort`). The exec unwind fails and does not change the record. |

## R-LATE. A `resume` after the end of its clause (`src/late_link.rs`)

`crates/weft-verified/src/kont_late.rs` has `late_quiet`, the decision of rule R-LATE of
the glue (`weft_sema::factgen::late`; `docs/plan/core-ir.md` 6, "Rule R-LATE as built"):
each block on each path of the clause body from the block of the make of a closure with a
`Kont` capture has a quiet terminator. Its postcondition: a true result gives
`spec_late_ok`.

| Item | Statement |
| --- | --- |
| `lemma_path_reach` | Each block of a run of the clause body from the start (a path along the successors) is in `spec_reach`. |
| `thm_late_path_quiet` | With `spec_late_ok`, each block of such a run is quiet: no code runs between the make and the exit of the clause frame. |
| `late_resume_linked` | A resume of a `Dropped` record fails with `AlreadyDropped` and does not change the record. |
| `thm_late_run` | For the result true of `late_quiet`: each block of each run of the clause from the make is quiet, and after `exit_clause` a resume of the continuation fails. |

Limits: the quiet flags and the successors come from the glue, which is not verified. That
a quiet terminator runs no code and does not wait is an argument about the interpreter.
The effects model has no closure that holds a continuation, so no model step stands for
the failed resume: the run stops there, and the weak facts of the `resume` node have more
paths than the run.

## L-copies. The copies of the facts (`src/copies_link.rs`)

Track P, "Fact copies as built" (`docs/plan/core-ir.md` 6). The theorems of
`glue_link.rs` are about the flat forms of the facts (`WFacts`, `FactGraph`,
`FlowFacts`). The checker makes them with the verified copies of
`crates/weft-verified/src/copies.rs` from one row form of its facts (`FactRows`,
made by `FnFacts::rows`). The postconditions say that each row is in the copy, and
that the copy has nothing else:

- `spec_w_of`: each relation of the `WFacts` is the list of rows, and each place is
  the place of the rows.
- `spec_flow_of`: each relation of the `FlowFacts` is the list of rows (`call_arg`
  without its third value), and each flag list has a flag exactly at the indices of its
  rows. `flow_facts` gives `None` only when a node of `may_abort` or `multi_at` is out
  of range.
- `spec_graph_of`: each row is in range, and a node of the `FactGraph` has a successor,
  a rebound variable, a use or a gen fact exactly when the rows have it.
- `spec_map_of`: a node has a mirror node exactly when the island or a landing row has
  it, with that mirror node; the same for the variables.

| Theorem | Statement |
| --- | --- |
| `lemma_rows_error` | On a copy (`spec_graph_of`), the W0301 error of the spec on the copy (`spec_raw_error`) is the error on the rows (`spec_rows_error`). |
| `thm_copies_w0301_all` | With `spec_w_of`, `spec_graph_of` and the checks of `thm_glue_w0301_all`, no node has `spec_rows_error`. |
| `thm_copies_w0301_pruned` | The same for the rows after the prune step, with the checks of `thm_glue_w0301_pruned`. |
| `thm_copies_effects_pruned` | With `spec_flow_of` for the rows after the prune step and the checks of `thm_glue_effects_pruned`, the copy has no `unconsumed`, `overwritten`, `abort_unhandled`, `use_after_move` or `live_across_multi`. |
| `lemma_island_mapped` | Each node of the island of a body is in its map. |

The vacuity guards: `ex_copies_not_vacuous` (the error of the spec on the rows holds on
an example, and a copy without a row of `cfg_edge` breaks `spec_graph_of`) and
`ex_flow_copy_not_vacuous`.

Gap: `FnFacts::rows` (one line for each relation) is not verified. The test
`crates/weft-check/tests/copies.rs` compares its rows with `bridge::each_fact` on the
corpus, and finds each dropped or added row.

## L-search. The W0301 decision of the checker (`src/search_link.rs`)

Track P, "The W0301 search as built" (`docs/plan/core-ir.md` 6). Before this stage,
the checker decided W0301 with its own search in `crates/weft-check/src/rules.rs` (the
parts of the graph, the shared searches of the whole graph, the evidence). Only the
agreement tests compared it with the spec. If it accepted a body with an error of the
spec, the body was safe only where a certificate also ran.

Now `crates/weft-verified/src/w0301_search.rs` decides it. `errors(s, r, rank, region)`
ensures, for each reference `v` and node `n`, `spec_hit(hits, v, n) ==
spec_rows_error(r, s.facts, v, n)`: the relation of the certificates. The parts:

- the graph of the rows of `cfg_edge` (`rows_graph`), the rows of `uses`, `rebound_at`,
  `points_into` and `writes_via` by reference (`flows::group`);
- the gen nodes: the witnesses of `W0301` (all candidates, kept by places in a hash
  table, or the nodes of a region of the caller), the gen decision (`gen_list`,
  `glue::spec_counts`) and `lemma_gen_all`, `lemma_gen_at`;
- the region of the caller is a hint. `closed_back` checks that it is closed under the
  backward rules from the uses (it holds each node of `spec_region` with no ranks).
  Then `lemma_restrict` (from `flows::lemma_region`) shows that the gen nodes in the
  region give the result of all gen nodes at each use. If the check fails, all
  candidates count;
- the search: `flows::reach_targets`, or the shared search of the whole graph of the
  gen set when no kill node is in its result (`lemma_kill_free`). A floor of ranks
  above each use gives no hit (`lemma_rank_floor`). The ranks are a hint:
  `check_monotone` checks them;
- the cache keeps the gen nodes of the references into the same places with no
  `writes_via`, with their gen set and a floor of their ranks (`keep_gens`,
  `spec_gens_ok`). The next such reference uses them and does not read the witnesses
  again;
- `lemma_rows_lfp`: the error on the rows is a use and the least fixpoint on the graph.

| Theorem | Statement |
| --- | --- |
| `thm_search_decides` | The result of `errors` decides W0301 on the rows (`spec_decides`). |
| `thm_search_accepts` | If the hits decide W0301 and have no hit of `v`, no node has `spec_rows_error` of `v`. |
| `thm_search_is_the_facts_relation` | On the copies of the rows with the gen sets of the spec, a hit is `spec_f_error` of the `FactGraph` (the relation of `thm_refines_sound`). |
| `thm_search_agrees_all`, `thm_search_agrees_pruned` | With the checks of `thm_copies_w0301_all` (`thm_copies_w0301_pruned`), the checker has no hit. |
| `ex_search_not_vacuous` | Vacuity guard: on the rows of the example of L-copies each decision has the hit `(0, 1)`, and so has `errors`; without the edge, no decision has it. |

What stays trusted: the row form (`FnFacts::rows`, as for L-copies), the hints (they
change only the work), the evidence (the witness that the diagnostic names:
`first_labels` and `whole_labels` have no specification, and the test
`the_evidence_of_a_search_is_the_first_gen_that_reaches_alone` and the agreement tests
check it), and the glue that puts the hits into `Violations` (one line for each hit).
L-rows below closes the row form and the hits.

## L-rows. The row form, the typed violations and the cover (`src/tables_link.rs`)

Track P, "The row form and the verdict as built" (`docs/plan/core-ir.md` 6). The ids of
the facts are verified types (`ids.rs`, trait `Id`). `tables::fact_rows` makes the row
form from the typed tables of `FnFacts` (`FnFacts::tables`, macro `tables!`: the name of
a relation is the name of its field in `FnFacts` and in `Tables`). `verdict::error_ids`
gives the typed W0301 errors of the hits, and `verdict::uncovered` gives the violations
that no error diagnostic holds; the driver adds an error for each.

| Theorem | Statement |
| --- | --- |
| `thm_rows_are_the_tables` | On the row form of the tables (`spec_rows_of`), a row of `uses`, `rebound_at` or `cfg_edge` is the row of a typed fact of the same relation, and each typed fact has its row (`ids::lemma_rows_are_facts` for each other relation). |
| `thm_error_ids_exact` | If the hits decide W0301 on the rows, the typed errors have `(v, n)` exactly when the spec has `error(v, n)` on the rows, and each error of the spec on the rows is a typed error. |
| `thm_checker_errors` | The steps of `rules::invalidation` (`fact_rows`, `errors`, `error_ids`) as one exec function: the result is the row form of the tables, and its typed errors are exactly the W0301 errors of the spec on it. |
| `thm_flow_ids_exact` | The typed facts of a list of pairs of the flow analyses (`ids2`) are exactly the pairs. |
| `thm_cover` | After the driver adds a diagnostic with the key of each index of `uncovered`, an error diagnostic holds each violation. |
| `ex_tables_not_vacuous`, `ex_error_ids_not_vacuous`, `ex_cover_not_vacuous` | Vacuity guards: the tables with `uses(v0, n1)` give the row `(0, 1)` only; on the rows of the example of L-copies the typed errors have `error(v0, n1)`; with keys `a`, `b` and a diagnostic with `a`, `uncovered` gives the index of `b` only. |

What stays trusted: the names of the fields (a relation of the rows is the field of
`FnFacts` with the same name; `tests/copies.rs` compares the rows with
`bridge::each_fact`), the copies of the place and variable records and of the counts
into the tables, the keys of the cover (`bridge::violation_keys` and the facts of the
diagnostics; a difference adds an error, it cannot remove one), the loop that adds the
diagnostics, and `Checked::ok`. The rules of the effect names (W0702, W0705, W0805, W0803, W0801, W0802) and the input flags (`param_rooted`, `fork_task`, `nonportable`, `uniq`) are verified now (`eff_names`, `tables::param_rooted`, `tables::task_flags`; see "The effect names and the input flags as built" in `docs/plan/core-ir.md`); `FnFacts` keeps the records in the verified types (`TPlace`, `VarFlags`, `THandler`, `RootKind`, `TaskKind`), and `FnFacts::tables` and `FnFacts::eff_tables` give them to the verified tables with no copy of a field (trusted-base item T3, `docs/plan/trusted-base.md`).

## Mutation tests

`cargo xtask verus-mutations link` runs the mutation tests. Each mutation changes a
copy of the sources in a temporary directory. The test passes if the link (the
check of the copies, then Verus) fails on the copy. The script does not change the repository. The script needs
`python3` and `verus`. It takes about three hours. All 417 mutations make
the link fail. For 182 of them, `crates/weft-verified` still verifies
alone.

```bash
cargo xtask verus-mutations link          # all mutations
cargo xtask verus-mutations link m3b l2   # some mutations
cargo xtask mutation-patches              # each patch applies (no Verus)
```

CI does not run the mutations (they take hours). The CI job `rust` runs
`cargo xtask mutation-patches`: each mutation of `link`, `effects` and
`borrowing` must apply to a copy of the sources and change it. Thus a
refactor that removes the text of a mutation makes CI fail. That task does
not show that Verus catches the mutation. After a change to the code of a
mutation, run `verus-mutations` for it.

The column "Core verifies" says if `crates/weft-verified` still verifies
alone on the copy. If it does, only the proofs in `proofs/` find the change.
For d1 and d2, only the lemma in `dataflow.rs` fails. The link uses the
postcondition of `lemma_step_sound`, and a failed lemma body does not change
that postcondition.

| Mutation | What it changes | Core verifies | Fails in |
| --- | --- | --- | --- |
| m1 | Rule 3 without the unstable step (spec and exec). | no | `weft-verified places.rs`, `places_link.rs` |
| m1b | As m1, and the lemmas of `places.rs` that need the unstable step change too. | no | `places_link.rs` |
| m2 | Rule 3 needs two steps after `m` (spec and exec). | no | `weft-verified places.rs`, `examples.rs`, `places_link.rs` |
| m11 | Rule 3 needs the unstable step after the first step past `m` (spec and exec). | no | `examples.rs`, `places_link.rs` |
| m3 | `Elem` and `Seg` do not alias (spec and exec). | no | `weft-verified places.rs`, `places_link.rs` |
| m3b | As m3, and `Seg` is not within `Elem` (spec and exec). | yes | `places_link.rs` |
| m4 | `Deref` does not alias `Deref` (spec and exec). | no | `weft-verified places.rs`, `places_link.rs` |
| m5 | Field steps alias without equal ids (spec and exec). | no | `weft-verified places.rs` (`lemma_step_class`), `dataflow_link.rs`, `places_link.rs` |
| m8 | Sides of different splits do not alias (spec and exec). | yes | `examples.rs`, `places_link.rs` |
| m9 | The same side of one split does not alias itself (spec and exec). | no | `weft-verified places.rs`, `places_link.rs` |
| m10 | The two sides of one split alias (spec and exec). | no | `weft-verified places.rs`, `examples.rs`, `places_link.rs` |
| m6 | Model: `lkills` without the unstable step. | yes | `borrowing layout_examples.rs`, `places_link.rs` |
| m7 | Model: only `Kid` steps are unstable. | yes | `borrowing layout_examples.rs`, `borrowing layout_proof.rs`, `examples.rs`, `places_link.rs` |
| d1 | Spec only: the fixpoint does not enter a kill node (`spec_closed`). | no | `weft-verified dataflow.rs` |
| d2 | Spec only: `spec_closed` has no propagation rule. | no | `weft-verified dataflow.rs` |
| d3 | `propagate` and `spec_edge` follow only the first successor (spec and exec). | no | `weft-verified window.rs`, `dataflow_link.rs` |
| d4 | Model: the B1 `killed` also kills through shared arguments. | yes | `dataflow_link.rs` |
| d5 | Model: `strict_child` also holds for the group itself. | yes | `dataflow_link.rs`, `examples.rs` |
| l1 | A dropped `multi` continuation can resume (spec and exec). | yes | `lifecycle_link.rs` |
| l2 | `consume` accepts an `Aborted` value (spec and exec). | no | `weft-verified lifecycle.rs` (`consume_or_fault`), `lifecycle_link.rs` |
| l3 | `drop_now` does not abort a fresh `multi` continuation (spec and exec). | no | `weft-verified lifecycle.rs` (`exit_clause`), `lifecycle_link.rs` |
| l4 | Model: a used `once` continuation can resume. | yes | `lifecycle_link.rs` |
| l5 | Model: `do_return` does not mark the dropped `once` record used. | yes | `lifecycle_link.rs` |
| l6 | `unwind` also runs `on abort` for a consumed value (spec and exec). | yes | `lifecycle_link.rs` |
| l7 | `drop_now` makes an aborted record `once` (spec and exec). | no | `weft-verified lifecycle.rs` (`exit_clause`), `lifecycle_link.rs` |
| l8 | `unwind` runs `on abort` for a type with no `on abort` (spec and exec). | yes | `lifecycle_link.rs` |
| l10 | Model: a call does not move the values into the callee. | yes | `lifecycle_link.rs` |
| l11 | `consume_or_fault` reports `Twice` for an aborted value (spec and exec). | yes | `lifecycle_link.rs` |
| l12 | `fork_multi` makes the copy `multi` (spec and exec). | yes | `lifecycle_link.rs` |
| l13 | `fork_multi` gives a fresh record, not the state of the original (spec and exec). | yes | `lifecycle_link.rs` |
| w1 | `edge_errors` does not check the cleanup side of a normal edge (exec only). | no | `weft-verified ir_wf.rs` |
| w2 | Spec only: `spec_term_ok` lets a cleanup block end with any terminator (no V3). | no | `weft-verified ir_wf.rs` |
| w3 | L4 spec: a handle does not need the moved slots live with the flags of the body (`v_handle_ok`). | yes | `eff_link.rs` |
| w4 | L4 spec: a handle keeps the moved slots live in the site (`v_post`). | no | `weft-verified eff_embed.rs`, `eff_link.rs` |
| w5 | L4 exec: `instr_ok` does not check the moves of a handle (exec only). | no | `weft-verified eff_embed.rs` |
| w6 | L4 spec: a handle body can take more linear parameters than the handle moves (`v_handle_ok`). | yes | `eff_link.rs` |
| f1 | `write_through` gives `writes_via` with no `below` check (exec only). | no | `weft-verified factgen.rs` |
| k1 | `call_main` drops the places of a result that the callee lends from `lends_mut` (exec only). | no | `weft-verified factgen.rs` |
| k2 | `end` gives `scope_end` on a cleanup path too (exec only). | no | `weft-verified factgen.rs` |
| k3 | `bind` gives no `rebound_at` (exec only). | no | `weft-verified factgen.rs` |
| k4 | `call_main` leaves out the part `muts` (spec and exec). | no | `weft-verified factgen.rs` (`lemma_call_kills`) |
| c1 | `cell_errors` does not check that the local of a use has a cell (exec only). | no | `weft-verified ir_cells.rs` |
| c2 | `cell_errors` does not check the state of a root against the state at the end of its predecessor (exec only). | no | `weft-verified ir_cells.rs` |
| c3 | `cell_errors` walks into a block that is not a root a second time, from another edge (exec only). | no | `weft-verified ir_cells.rs` |
| t1 | `temp_errors` accepts a temporary with two `Live` statements (exec only). | no | `weft-verified ir_temps.rs` |
| gv1 | Glue validation: `refines` does not check the kills of the mirror against the kills of the facts (exec only). | no | `weft-verified ir_refine.rs` |
| gv2 | Glue validation: an edge from a node outside the body that is not inert can go into the body (spec and exec). | yes | `refine_link.rs` |
| gv3 | Glue validation: a walk of the mirror can go through a node that kills a mapped variable (spec and exec). | yes | `refine_link.rs` |
| gv4 | Glue validation: a variable with no mirror variable can have a `gen` fact in the body (spec and exec). | yes | `refine_link.rs` |
| gv5 | Glue validation: the mirror does not need the uses of the facts (spec and exec). | yes | `refine_link.rs` |
| gv6 | Glue validation: an inert node can invalidate a variable that the body uses (spec and exec). | yes | `refine_link.rs` |
| gv7 | Glue validation: the check of the nodes in no body does not look at the fixpoint of a use (exec only). | no | `weft-verified ir_refine.rs` |
| gv8 | Glue validation: node 0 can have a W0301 error when it is in no body (spec only). | yes | `refine_link.rs` |
| qk1 | Glue validation: a node on a walk can kill a mapped variable that the target node of the facts uses (spec and exec). | yes | `refine_link.rs` |
| qk2 | Glue validation: a node on a walk can kill a mapped variable that the target node of the facts does not kill (spec and exec). | yes | `refine_link.rs` |
| qk3 | Glue validation: `quiet` checks no variable of the facts that maps to a killed variable (exec only). | no | `weft-verified ir_refine.rs` |
| fv1 | Glue validation, late kills: `fact_valid_at` says valid when the node is in the least fixpoint of the facts (exec only). | no | `weft-verified ir_refine.rs` |
| fv2 | Glue validation, late kills: `spec_quiet` allows each kill of a mapped variable, also for a variable that is invalid at the node of the facts (spec only). | yes | `refine_link.rs` |
| fv3 | Glue validation, late kills: the exec `quiet` accepts a kill that the facts do not make when the variable is invalid at the node (exec only). | no | `weft-verified ir_refine.rs` |
| ev1 | Effects glue validation: a live value in a slot need not have the `on abort` flag of its type (spec only). | yes | `eff_refine_link.rs` |
| ev2 | Effects glue validation: a live value in a slot can be at the end of its scope (no `unconsumed` check; spec only). | yes | `eff_refine_link.rs` |
| ev3 | Effects glue validation: a node that gives a live value a new value needs no `Acquire` of its slot (spec only). | yes | `eff_refine_link.rs` |
| ev4 | Effects glue validation: `spec_kept` does not look at the nodes before the found node (spec only). | no | `weft-verified eff_refine.rs`, `eff_refine_link.rs` |
| ev5 | Effects glue validation: an abort point can take the slot of the live value (spec and exec). | yes | `eff_refine_link.rs` |
| ev6 | Effects glue validation: a moved continuation can still be resumable at the node (no `moved` check; spec only). | yes | `eff_refine_link.rs` |
| ev7 | Effects glue validation: a value that moves into a task need not be live with no `on abort` at the node (spec only). | yes | `eff_refine_link.rs` |
| ev8 | Effects glue validation: a call that does not take the slot counts as a cancel of the slot (spec and exec). | yes | `eff_refine_link.rs` |
| ev9 | Effects glue validation: a node of a chain need not go on to the next node (spec only). | yes | `eff_refine_link.rs` |
| ev10 | Effects glue validation: a value with no slot can be live where an abort can end it (`spec_direct` without the abort premise; spec only). | yes | `eff_refine_link.rs` |
| ev11 | Effects glue validation: the check does not compare the `on abort` flag of a live value in a slot with its type (exec only). | no | `weft-verified eff_refine.rs` |
| ev12 | Effects glue validation: the chain needs no `resume` or `capture` where the facts use a continuation (spec only). | yes | `eff_refine_link.rs` |
| ev13 | Effects glue validation: the check of the nodes in no body does not look at `abort_unhandled` (exec only). | no | `weft-verified eff_refine.rs` |
| ev14 | Effects glue validation: a node in no body can have an `abort_unhandled` (spec only). | yes | `eff_refine_link.rs` |
| ev15 | Effects glue validation: `flow_wf` does not check the second item of a pair (exec only). | no | `weft-verified eff_refine.rs` |
| ew1 | Effects certificate, W0302, W0502 and W0503: `eff_moves` does not look at `live_across_multi` (exec only). | no | `weft-verified eff_refine.rs` |
| ew2 | Effects certificate: the check of the nodes in no body does not look at `live_across_multi` (exec only). | no | `weft-verified eff_refine.rs` |
| ew3 | Effects certificate spec: a node in no body can have a `live_across_multi` (spec only). | yes | `eff_refine_link.rs` |
| ew4 | Effects certificate: `moves_multi` gives the pairs of `use_before_set` for `use_after_move` (exec only). | no | `weft-verified eff_refine.rs` |
| ew5 | Effects certificate, W0503: `spec_moves_ok` and `eff_moves` do not look at `live_across_multi` (spec and exec). | yes | `eff_refine_link.rs` |
| ew6 | Effects certificate, W0302 and W0502: `spec_moves_ok` and `eff_moves` do not look at `use_after_move` (spec and exec). | yes | `eff_refine_link.rs` |
| gs1 | Glue inputs: `gen_rows` counts a mutation at a node with `writes_via` (exec only). | no | `weft-verified glue.rs` |
| gs2 | Glue inputs: `spec_gens_exact` lets the facts leave out a gen fact of the spec (spec only). | no | `weft-verified glue.rs`, `glue_link.rs` |
| gs3 | Glue inputs: `ir_cover` covers each node below the length of a map (exec only). | no | `weft-verified glue.rs` |
| gs4 | Glue inputs: `spec_ir_cover` lets a node be covered with no map of a body (spec only). | yes | `glue_link.rs` |
| gs5 | Glue inputs: `ir_marks` finds no W0301 error of a variable (exec only). | no | `weft-verified glue.rs` |
| gs6 | Glue inputs: `spec_ir_same` compares the W0301 verdict of variable 0 only (spec only). | yes | `glue_link.rs` |
| gs7 | Glue inputs: `eff_same_verdict` does not compare `abort_unhandled` (exec only). | no | `weft-verified glue.rs` |
| gs8 | Glue inputs: `spec_eff_cover` lets a node be covered with no map of a body (spec only). | yes | `glue_link.rs` |
| gs9 | Glue inputs: `spec_eff_same` does not compare `live_across_multi` (spec only). | yes | `glue_link.rs` |
| cp1 | Fact copies: `copy_of` leaves out the first row (exec only). | no | `weft-verified copies.rs` |
| cp2 | Fact copies: `w_facts` copies `owner` as `points_into` (exec only). | no | `weft-verified copies.rs` |
| cp3 | Fact copies: the copy of `call_arg` keeps the third value, not the second (exec only). | no | `weft-verified copies.rs` |
| cp4 | Fact copies: `flags_of` leaves out the flag of the first index (exec only). | no | `weft-verified copies.rs` |
| cp5 | Fact copies: `fact_graph` gives node 0 no successor (exec only). | no | `weft-verified copies.rs` |
| cp6 | Fact copies: `spec_graph_of` lets the copy leave out a rebound variable (spec only). | no | `weft-verified copies.rs` |
| cp7 | Fact copies: `spec_rows_closed` does not stop at a node that rebinds the variable (spec only). | no | `weft-verified copies.rs` |
| cp8 | Fact copies: `spec_w_of` does not relate `owner` to the rows (spec only). | yes | `copies_link.rs` |
| cp9 | Fact copies: `spec_flow_of` does not relate the flags of `may_abort` to the rows (spec only). | yes | `copies_link.rs` |
| cp10 | Fact copies: `index_of` leaves out the first row (exec only). | no | `weft-verified copies.rs` |
| cp11 | Fact copies: `spec_map_of` does not relate the node map to the island (spec only). | yes | `copies_link.rs` |
| ws1 | W0301 search: `closed_back` does not check that the region holds each target (exec only). | no | `weft-verified w0301_search.rs` |
| ws2 | W0301 search: `var_reach` uses the search of the whole graph also when a kill node is in it (exec only). | no | `weft-verified w0301_search.rs` |
| ws3 | W0301 search: `gen_list` counts a mutation at a node with `writes_via` (exec only). | no | `weft-verified w0301_search.rs` |
| ws4 | W0301 search: `var_hits` uses the region of the caller with no check (exec only). | no | `weft-verified w0301_search.rs` |
| ws5 | W0301 search: `var_hits` skips a reference with no `rebound_at` (exec only). | no | `weft-verified w0301_search.rs` |
| ws6 | W0301 search: the postcondition of `errors` says only that each hit is an error (spec only). | yes | `search_link.rs` |
| ws7 | W0301 search: `var_reach` takes the greatest rank of the gen nodes as the floor (exec only). | no | `weft-verified w0301_search.rs` |
| ws8 | W0301 search: `var_hits` uses the gen nodes of the cache also for a reference with `writes_via` (exec only). | no | `weft-verified w0301_search.rs` |
| ws9 | W0301 search: `var_hits` keeps the gen nodes of a reference with `writes_via` in the cache (exec only). | no | `weft-verified w0301_search.rs` |
| ws10 | W0301 search: `keep_gens` keeps the first gen set in place of the gen set of the entry (exec only). | no | `weft-verified w0301_search.rs` |
| af1 | Effects glue validation, tokens: the slot of a token need not be live at the first node of the chain when `spec_tok` holds (spec only). | yes | `affine_link.rs` |
| af2 | Effects glue validation, tokens: a use of a token need not have a `Consume` in the chain (spec only). | yes | `affine_link.rs` |
| af3 | Effects glue validation, tokens: the `Consume` of a use need not see the state of the first node (spec only). | yes | `affine_link.rs` |
| af4 | Effects glue validation, tokens: the copy point of a `once` token need not have the slot live exactly when `spec_held` holds (spec only). | yes | `affine_link.rs` |
| af5 | Effects glue validation, tokens: a `once` token at a `multi` node need not have a copy point (spec and exec). | yes | `affine_link.rs` |
| af6 | Effects glue validation, tokens: `find_use` does not compare the state of the `Consume` with the first node (exec only). | no | `weft-verified eff_refine.rs` |
| af7 | Effects glue validation, tokens: the state of a token does not look at `moved` (spec and exec). | yes | `affine_link.rs` |
| ln1 | Effects glue validation, linear uses: the slot of a used linear value can be live at the first node when the value is moved (spec only). | yes | `affine_link.rs` |
| ln2 | Effects glue validation, linear uses: the node that takes the value need not see the state of the first node (spec only). | yes | `affine_link.rs` |
| ln3 | Effects glue validation, linear uses: a use of a linear value need not have a node that takes the value out of the slot (spec and exec). | yes | `affine_link.rs` |
| ln4 | Effects glue validation, tokens: a live reference into a `!Move` value does not hold it across a `multi` node (spec only). | no | `weft-verified eff_refine.rs`, `affine_link.rs` |
| ln5 | Effects glue validation, tokens: the copy point of a `once` token has the slot live exactly when the value is live after the node, with no reference or argument into it (spec and exec). | yes | `affine_link.rs` |
| ln6 | Effects glue validation, the part on the facts: each variable with a slot counts as decided by the model (spec and exec). | yes | `affine_link.rs` |
| ln7 | Effects glue validation, linear uses: `lin_use_ok` does not check that a live slot has a value that is not moved (exec only). | no | `weft-verified eff_refine.rs` |
| ln8 | Effects glue validation, linear values: the copy rule of a linear `once` value at a `multi` node is not a rule of the node (spec only). | yes | `affine_link.rs` |
| ln9 | Effects glue validation, linear values: the copy rule of a linear `once` value looks only at `live_out`, not at a reference or a call argument (spec and exec). | yes | `affine_link.rs` |
| fr1 | Row form: `rows2` swaps the two indices of a fact (exec only). | no | `weft-verified ids.rs` |
| fr2 | Row form: `fact_rows` takes `uses` from `rebound_at` (exec only). | no | `weft-verified tables.rs` |
| fr3 | Row form: `spec_rows_of` does not fix `uses` (spec only). | yes | `tables_link.rs` |
| fr4 | Row form: `is_wild_step` does not test `unstable` (exec only). | no | `weft-verified tables.rs` |
| fr5 | Row form: `place_row` tests the first step for a wildcard (exec only). | no | `weft-verified tables.rs` |
| fr6 | Typed errors: `hit_rows` gives `(node, var)` (exec only). | no | `weft-verified verdict.rs` |
| fr7 | Cover: `spec_uncovered` lists only keys that are not held, not each one (spec only). | yes | `tables_link.rs` |
| fr8 | Cover: `has_key_sorted` does not find a key when the diagnostics have one key (exec only). | no | `weft-verified verdict.rs` |
| fr9 | Ids: `of_ix` cuts an index above `u32::MAX` (exec only). | no | `weft-verified ids.rs` |
| fr10 | Row form: `flag_col` gives `immovable` for `once` (exec only). | no | `weft-verified tables.rs` |
| fr11 | Row form: `rows3` drops the number of each fact of `call_arg` (exec only). | no | `weft-verified ids.rs` |
| fr12 | Cover: `uncovered` looks up each key in an empty index (exec only). | no | `weft-verified verdict.rs` |
| vr1 | Signature rules: `within_ix` does not compare the roots (exec only). | no | `weft-verified sig_rules.rs` |
| vr2 | Signature rules: `inside_ix` of a plain stated place does not look at the unstable steps (exec only). | no | `weft-verified sig_rules.rs` |
| vr3 | Signature rules: `s_inside_stated` lets a reference go down an unstable step (spec only). | no | `weft-verified sig_rules.rs` |
| vr4 | W0703: `mutation_rules` does not look at `has_signature()` (exec only). | no | `weft-verified sig_rules.rs` |
| vr5 | W0312: `alias_conflict` does not compare the parameters (exec only). | no | `weft-verified sig_rules.rs` |
| vr6 | W0203: `arg_outside` takes the stated place of another parameter of the call (exec only). | no | `weft-verified sig_rules.rs` |
| vr7 | W0406: `not_uniq` looks up the key of the argument 0 for each parameter (exec only). | no | `weft-verified sig_rules.rs` |
| vr8 | W0403: `fork_captures` does not look at `uniq(V)` (exec only). | no | `weft-verified task_modes.rs` |
| vr9 | `pinned`: `pin_base` forgets `opaque(T)` (exec only). | no | `weft-verified task_modes.rs` |
| vr10 | `pinned`: `stealable` follows `spawns_in` in the wrong direction (exec only). | no | `weft-verified task_modes.rs` |
| vr11 | `pinned`: the spec and the code forget `nonportable(V)` (spec and exec). | yes | `vrules_link.rs` |
| vr12 | `pinned`: `s_pin_closed` forgets the rule of `spawns_in` (spec only). | no | `weft-verified task_modes.rs`, `vrules_link.rs` |
| vr13 | `has_pair` looks up the key with 0 as its second value (exec only). | no | `weft-verified pair_index.rs` |
| vr14 | `pair_index` gives an empty index (exec only). | no | `weft-verified pair_index.rs` |
| vr15 | W0203: `arg_outside` reads only the first fact with the key of the parameter (exec only). | no | `weft-verified sig_rules.rs` |
| gx1 | Effect names: `names_of` gives the number of the last distinct name to each name (exec only). | no | `weft-verified eff_names.rs` |
| gx2 | Effect names: `names_of` makes each name a new distinct name (exec only). | no | `weft-verified eff_names.rs` |
| gx3 | Effect names: `number_lists` gives the numbers of all the names to each list (exec only). | no | `weft-verified eff_names.rs` |
| gx4 | W0702: `effect_rules` checks the performs against the standard effects (exec only). | no | `weft-verified eff_names.rs` |
| gx5 | W0705: the keys of `outside3` do not hold the number of the name (exec only). | no | `weft-verified eff_names.rs` |
| gx6 | W0801: a clause forwards the effect of its handler whatever effect it performs (exec only). | no | `weft-verified eff_names.rs` |
| gx7 | `param_rooted`: the root of a closure argument needs a declaration too (exec only). | no | `weft-verified tables.rs` |
| gx8 | `task_flags`: the list `nonportable` has the flags `uniq` (exec only). | no | `weft-verified tables.rs` |
| gx9 | W0801: `s_forwards` forgets the rule of `sim_root(H)` (spec only). | no | `weft-verified eff_names.rs` |
| gx10 | Effect names: `s_rows_ok` does not bound the count of performs (spec only). | yes | `names_link.rs` |
| gx11 | `s_task_facts_of` does not join the list `uniq` to the tables (spec only). | yes | `vrules_link.rs` |
| sx1 | Sorted index: `lower_bound` takes the wrong half of the positions (exec only). | no | `weft-verified sorted.rs` |
| sx2 | Sorted index: `merge` takes the key of `b` when it is greater (exec only). | no | `weft-verified sorted.rs` |
| sx3 | Sorted index: `msort` forgets the position of a range of one key (exec only). | no | `weft-verified sorted.rs` |
| sx4 | Sorted index: `bytes_le` puts a string after the strings that it starts (exec only). | no | `weft-verified sorted.rs` |
| sx5 | Sorted index: the order of the pairs does not compare the second value (exec only). | no | `weft-verified sorted.rs` |
| sx6 | Sorted index: `find` does not check the key at the lower bound (exec only). | no | `weft-verified sorted.rs` |
| sx7 | Sorted index: `s_lex` puts a string before all strings (spec only). | no | `weft-verified sorted.rs` |
| wh1 | Growing index: `runs_find` does not compare the key at the lower bound (exec only). | no | `weft-verified sorted.rs` |
| wh2 | Growing index: `runs_add` puts the position 0 after the new position (exec only). | no | `weft-verified sorted.rs` |
| wh3 | Growing index: `runs_find` gives the first position of a run (exec only). | no | `weft-verified sorted.rs` |
| wh4 | Order of the lists: `words_le` puts a list after the lists that it starts (exec only). | no | `weft-verified sorted.rs` |
| wh5 | Order of the lists: `s_lexw` puts a list before all lists (spec only). | no | `weft-verified sorted.rs` |
| wh6 | W0301 caches: `find_row` gives position 0 for each found key (exec only). | no | `weft-verified w0301_search.rs` |
| wh7 | W0301 caches: `spec_sets_ok` drops the sorted index of the gen lists (spec only). | no | `weft-verified w0301_search.rs` |
| wh8 | W0301 caches: `spec_cache_ok` drops the sorted index of the place lists (spec only). | no | `weft-verified w0301_search.rs` |
| bt1 | Input facts: `step_pairs` keeps only the pairs with `step_within` (exec only). | no | `weft-verified input_facts.rs` |
| bt2 | Input facts: the key of a place has no class of the last step (exec only). | no | `weft-verified input_facts.rs` |
| bt3 | Input facts: `place_facts` gives `unstable` for a wildcard step (exec only). | no | `weft-verified input_facts.rs` |
| bt4 | Input facts: `s_place_facts` reads `wildcard` as a one-place step (spec only). | no | `weft-verified input_facts.rs` |
| bt5 | Input facts: `s_step_pairs` does not need each pair of `step_within` (spec only). | yes | `input_link.rs` |
| bt6 | Input facts: `s_comparable` does not compare the roots (spec only). | no | `weft-verified input_facts.rs` |
| bt7 | Input facts: `place_facts` gives no `param_rooted` for a place with steps (exec only). | no | `weft-verified input_facts.rs` |
| bt8 | Input link: `thm_input_places` does not prove `s_step_alias` of the tables from `s_step_alias` of the `WFacts` (proof only). | yes | `input_link.rs` |
| e1 | `embed_errors` does not check that the checker invalidates below a mutable argument (exec only). | no | `weft-verified ir_embed.rs` |
| e2 | `embed_errors` does not check for a use where the variable can be unbound (exec only). | no | `weft-verified ir_embed.rs` |
| e3 | `spec_facts_ok` drops the rule that the checker invalidates below a mutable argument. | yes | `embed_link.rs` |
| e4 | `unbound_nodes` does not start `unb` at a node that ends a variable. | no | `ir_embed.rs` |
| e5 | `spec_bound_ok` drops the rule that `unb` holds at a node that ends a variable. | yes | `embed_link.rs` |
| e6 | `has_group` compares only the roots of the groups of a binding, not the paths (exec only). | no | `weft-verified ir_embed.rs` |
| e7 | `set_below` looks only at the first possible group of a mutable argument (exec only). | no | `weft-verified ir_embed.rs` |
| e8 | `set_invalidated_at`: an instruction invalidates a reference only if it invalidates each of its possible groups. | yes | `multi_link.rs` |
| e9 | Model: `sub_m` and `sub_w` let a successor state give a reference fewer possible groups. | yes | `borrowing multi.rs`, `borrowing rc.rs`, `multi_link.rs` |
| h1 | `mutation_kills` does not check a wildcard change (exec only). | no | `weft-verified w0301.rs` |
| h2 | `free_kills` does not check the overlap of a moved part (exec only). | no | `weft-verified w0301.rs` |
| h3 | The frees of a move do not check `part_moved_at` (exec only). | no | `weft-verified w0301.rs` |
| h4 | `overlaps` compares the places, not their outermost wildcard bases (exec only). | no | `weft-verified w0301.rs` |
| h5 | `candidates` takes the changers of the first root only (exec only). | no | `weft-verified w0301.rs` |
| h6 | `witness` does not look at the frees of the node (exec only). | no | `weft-verified w0301.rs` |
| h7 | The changers of a root do not have the nodes that lend a place of it (exec only). | no | `weft-verified w0301.rs` |
| h8 | Spec only: `s_invalidated_at` drops rule 3 (a moved part invalidates each overlapping reference). | no | `weft-verified w0301.rs` |
| f2 | `live_ok` does not check the locals after a `Free` (exec only). | no | `weft-verified ir_embed.rs` |
| l9 | A `Free` invalidates no variable (`invalidated_at`). | yes | `dataflow_link.rs`, `factgen_link.rs` |
| p1 | `group_ok` does not compare the path of a `BorrowPath` (exec only). | no | `weft-verified ir_embed.rs` |
| p2 | The B1 group of a `BorrowPath` is the root group (`instr_groups_ok_l`). | yes | `dataflow_link.rs` |
| r1 | `spec_ret_node_ok` lets another node go into a `Ret` node. | yes | `embed_link.rs` |
| r2 | `spec_result_ok` does not compare the group of the destination with the group of the result (spec and exec). | no | `weft-verified ir_embed.rs`, `embed_link.rs` |
| r3 | Model: `ret_ok` does not need the anchor group to survive the call. | yes | `borrowing soundness.rs`, `borrowing modular.rs` |
| v1 | `gen_missing` does not check the closure values whose captured groups a node invalidates (exec only). | no | `weft-verified ir_embed.rs` |
| v2 | `spec_eff_args` drops the captured references of an invoked closure value (spec and exec). | yes | `embed_link.rs` |
| v3 | L2-clo: an `Invoke` passes no captured groups (`call_sgroups`). | yes | `clo_link.rs` |
| v4 | L2-clo: a `Free` does not invalidate a closure value with a captured group of its root. | yes | `clo_link.rs` |
| a1 | `accepts` does not check the uses in the fixpoint (exec only). | no | `weft-verified ir_embed.rs` |
| a2 | `spec_kill_of` and `accepts` kill each variable at each node (spec and exec). | yes | `embed_link.rs` (`lemma_accepts`) |
| v5 | `spec_kinds_ok` drops the rule that a `MkClosure` gives the captured references of its closure value, or a list that covers them (spec and exec). | yes | `embed_link.rs`, `stores_link.rs` |
| u1 | Wildcard places: `spec_below_at` and `below_at` kill a wildcard group only when the mutated group is at or above its base (spec and exec). | yes | `embed_link.rs` |
| u2 | Wildcard places: `spec_covers` and `has_group` let a group that is not a wildcard group cover a wildcard group with the same path (spec and exec). | yes | `embed_link.rs` |
| u3 | Wildcard places: the anchor of a result on a wildcard argument is not a wildcard group (`spec_anchor_one`, `anchor_one`; spec and exec). | yes | `embed_link.rs` |
| u4 | Rule 4: `spec_is_own` and `inv_group` also skip a captured reference that is the reference itself (spec and exec). | yes | `embed_link.rs` |
| u5 | Wildcard places: `spec_grow` and `all_in` add the labels to a wildcard source group (spec and exec). | yes | `embed_link.rs` |
| u6 | L2-IR: a wildcard group of the mirror stands only for its base group (`den_at`). | yes | `embed_link.rs` |
| n1 | W0405 does not check a write of the task against a read of the node (spec and exec). | no | `weft-verified task_conflict.rs`, `tasks_link.rs` |
| n2 | W0405 does not check a mutation of the node against a read of the task (spec and exec). | no | `weft-verified task_conflict.rs`, `tasks_link.rs` |
| n3 | `task_conflicts` checks only the nodes where the task is not active (exec only). | no | `weft-verified task_conflict.rs` |
| n4 | `tfacts_ok` does not ask that `mutates_at` covers the parent writes. | yes | `tasks_link.rs` |
| g1 | `linear_violations` ignores `empty_at`: a new value with no linear part is live (exec only). | no | `weft-verified flows_linear.rs` |
| g2 | Spec only: the first rule of `abort_unhandled` drops `!spared_at`. | no | `weft-verified flows_linear.rs` |
| g3 | `multi_violations` drops `once_var(V) :- immovable(V)` (exec only). | no | `weft-verified flows_multi.rs` |
| g4 | Spec only: `live_in` follows `live_out` also at a node that rebinds the variable. | no | `weft-verified flows_multi.rs` |
| po1 | `multi_nodes` drops the `performs_once_at` check: each perform of a `clause_multi` capability is a `multi` node (exec only). | no | `weft-verified flows_multi.rs` |
| po2 | Spec only: `spec_multi_perform` drops `!performs_once_at(P, Cap)`. | no | `weft-verified flows_multi.rs`, `affine_link.rs` |
| po3 | `multi_at` drops `!performs_once_at(P, Cap)` (spec and exec): the rule of before. | yes | `affine_link.rs` (`ex_once_perform_not_vacuous`) |
| po4 | `multi_at` takes a `performs_once_at` row of any capability at the node (spec and exec). | no | `weft-verified flows_multi.rs` |
| po5 | `fact_rows` gives the rows of `performs_at` as `performs_once_at` (exec only). | no | `weft-verified tables.rs` |
| po6 | `flow_facts` gives no rows of `performs_once_at` (exec only). | no | `weft-verified copies.rs` |
| g5 | `reach_targets` stops the backward search also at a target that is a kill node (spec and exec of `spec_kill_at`). | no | `weft-verified flows.rs` |
| g6 | Spec only: `moved` and `unset` go on after a node that rebinds the variable. | no | `weft-verified flows_moves.rs` |
| g7 | `moves_violations` reports each move as `moved_immovable` (exec only). | no | `weft-verified flows_moves.rs` |
| g8 | `check_monotone` accepts ranks that go down along an edge (exec only). | no | `weft-verified flows.rs` |
| i1 | `search` goes on past a kill node (exec only). | no | `weft-verified flows.rs` |
| i2 | `reach_targets` does not clear the flags of the forward search (exec only). | no | `weft-verified flows.rs` |
| i3 | `reach_targets` gives the flags of the backward search, not of the forward search (exec only). | no | `weft-verified flows.rs` |
| i4 | `search` does not list a node that it marks (exec only). | no | `weft-verified flows.rs` |
| q1 | L4 spec: `resume` does not need `k` (`v_instr_ok`). | yes | `eff_link.rs` (`lemma_instr`), `eff_examples.rs` (`ex_twin_rejected`) |
| q2 | L4 spec: the multi rule forgets `k` (`v_all_many`). | no | `weft-verified eff_embed.rs`, `eff_link.rs`, `eff_examples.rs` |
| q3 | L4 spec: an edge can add `k` (`v_flows` without `b.k ==> a.k`). | no | `weft-verified eff_embed.rs`, `eff_link.rs`, `eff_examples.rs` |
| q4 | L4 exec: `instr_ok` checks the abort rule at a `multi` perform (exec only). | no | `weft-verified eff_embed.rs` |
| q5 | L4 spec: a call keeps the moved slots live in the caller (`v_remove_moves`). | no | `weft-verified eff_embed.rs`, `eff_link.rs` (`lemma_post`) |
| q6 | L4 spec: the entry state of each block has `k` (`v_entry`). | no | `weft-verified eff_embed.rs`, `eff_link.rs` (`lemma_entry`) |
| q7 | L4 spec: a perform does not need its capability in scope. | yes | `eff_link.rs` (`lemma_instr`), `rows_link.rs` |
| o1 | `overlaps` checks only that `p` can be a prefix of `q` (spec and exec). | no | `weft-verified w0301.rs`, `footprint_link.rs`, `tasks_link.rs` |
| o2 | `within` takes the elements step as within a split side (spec and exec), and the lemmas of `places.rs` that then fail are dropped. | yes | `footprint_link.rs` |
| o3 | `inside_stated` does not check that only stable steps follow a plain stated place (spec and exec). | no | `weft-verified sig_rules.rs`, `footprint_link.rs` |
| o4 | `inside_stated` holds for a wildcard place with no base (spec and exec). | yes | `footprint_link.rs` |
| s1 | `spec_place_within` and `row_covered` drop the root check (spec and exec). | yes | `summary_link.rs` |
| s2 | `row_covered` reports a row with no effect as covered when no place holds it (exec only). | no | `weft-verified summary_check.rs` |
| s3 | `target_ok` accepts a mutable target of a parameter with no row. | yes | `summary_link.rs` |
| x1 | L5 exec: `filter` keeps the performs whose row test is the wrong one (exec only). | no | `weft-verified eff_rows.rs` |
| x2 | L5 spec: the row of the runtime is the standard effects also with no runtime (`spec_runtime_row`). | no | `weft-verified eff_rows.rs`, `rows_link.rs` |
| x3 | L5 mirror: a perform of an effect out of the row gets capability 0 (`r_cap`). | yes | `rows_link.rs` |
| x4 | L5 mirror: each harness block handles effect 0, not the effect of the row. | yes | `rows_link.rs` |
| x5 | L5 exec: `started_check` gives no W0803 with no runtime (exec only). | no | `weft-verified eff_rows.rs` |
| y1 | L5b exec: `resolve_chain` does not stop at an environment that adds the effect with no handler (exec only). | no | `weft-verified eff_sites.rs` |
| y2 | L5b spec and exec: the walk of `resolve_chain` goes on past a captured capability. | no | `weft-verified eff_sites.rs` |
| y3 | L5b spec and exec: `made_site_core` does not intersect with the old destinations. | no | `weft-verified eff_sites.rs`, `sites_link.rs` |
| y4 | L5b embedding: `env_e` adds no effect for a row that adds the effect. | yes | `sites_link.rs` |
| y5 | L5b model: `in_resolve_all` of `made_site.rs` does not stop at a captured capability. | yes | `sites_link.rs` |
| y6 | L5b spec and exec: `pass_ops` passes each operation on, also one that a local clause serves. | yes | `sites_link.rs` |
| y7 | L5b spec and exec: `kept_clauses` keeps the clauses whose operation is not in the walk set. | yes | `sites_link.rs` |
| z1 | L5b exec: `first_escape` does not look at the value of the `handle` (exec only). | no | `weft-verified eff_escape.rs` |
| z2 | L5b mirror: the handled body of `esc_mirror` returns no capability, also when a carrier escapes. | yes | `escape_link.rs` |
| z3 | L5b spec and exec: W0313 looks only at the first carrier (`spec_no_escape`, `first_escape`). | yes | `escape_link.rs`, `eff_escape.rs` (in the link run) |
| j1 | W0504 spec: `resume` needs only a clause, also of a `fail` operation (`v_resume_allowed` without the mode). | no | `weft-verified eff_embed.rs` (`resume_allowed`), `eff_link.rs` (`lemma_instr`) |
| j2 | W0504 exec: `resume_allowed` allows a clause of `fail` (exec only). | no | `weft-verified eff_embed.rs` |
| j3 | W0504 exec: `rejected_uses` rejects no use (exec only). | no | `weft-verified eff_embed.rs` |
| j4 | L4 spec and exec: a suspension point that passes up a `fail` operation needs no `on abort` (`v_susp_ok`, `susp_ok`). | yes | `eff_link.rs` (`lemma_susp`) |
| j5 | L4 spec and exec: a `fail` perform needs no `on abort` (`v_perform_ok`, `instr_ok`). | yes | `eff_link.rs` (`lemma_instr`) |
| j6 | L4 embedding: a `fail` operation of the mirror is a `once` operation of the model (`mode_of`). | yes | `eff_link.rs` |
| j7 | L4 spec and exec: the multi rule counts only a `once` continuation, not a `fail` one (`v_all_many`, `all_many`). | yes | `eff_link.rs` |
| cr1 | R-LATE exec: `late_quiet` does not check the flag of a seen block. | no | `weft-verified kont_late.rs` |
| cr2 | Lifecycle exec: `exit_clause` does not end a record that it does not drop. | no | `weft-verified lifecycle.rs` |
| cr3 | R-LATE spec: `spec_reach` has no step along an edge, so `spec_late_ok` asks only for the start block. | yes | `late_link.rs` |
| cr4 | R-LATE exec: `late_quiet` does not check that the seen blocks are closed under the successors. | no | `weft-verified kont_late.rs` |
| nv1 | B2+: `instr_groups_ok_m` does not check that the groups of a `JoinClo` value are the groups of its parts, or cover them. | yes | `multi_link.rs` |
| nv2 | B2+: the validator does not check that the captures of a `JoinClo` value are the captures of its parts, or cover them (`spec_kinds_ok`, `kinds_ok`; spec and exec). | yes | `embed_link.rs` |
| nv3 | B2+: `cuses` says that a `JoinClo` uses no closure value. | yes | `multi_link.rs` |
| nv4 | B2+: the validator says that a `JoinClo` reads no variable (`spec_uses`, `used`; spec and exec). | yes | `embed_link.rs` |
| ld1 | Load: the validator says that a `Load` does not read `held` (`spec_uses`, `used`; spec and exec). | yes | `embed_link.rs` (`lemma_uses_c`) |
| ld2 | Load: the validator checks the groups of the destination of a `Load` against the groups of `src`, not of `held` (`spec_group_ok`, `group_ok`; spec and exec). | yes | `embed_link.rs` (`lemma_node_groups`) |
| ld3 | Load: `uses` of the link says that a `Load` does not read `held`. | yes | `multi_link.rs` (`lemma_edge_vars_m`) |
| ld4 | Load: `embed_instr` swaps `src` and `held` of a mirror `Load`. | yes | `embed_link.rs` (`lemma_node_groups`) |
| hd1 | Held: the load analysis does not count a change of the storage of the root (`spec_touches`; spec and exec). | yes | `held_link.rs` |
| hd2 | Held: the load analysis does not count a store of another variable with the home (`spec_stores_other`; spec and exec). | yes | `held_link.rs` |
| hd3 | Held: the start is not a store of an unknown value when `held` is not a parameter with the home (spec and exec). | yes | `held_link.rs` |
| hd4 | Held: a load does not need `held` to have the home of the root of the load (spec and exec). | yes | `held_link.rs` |
| hd5 | Held exec: `stores_other` does not count a kill of another version with the home (exec only). | no | `weft-verified ir_held.rs` |
| hd6 | Held: in a slot trace, a binding of a variable with a home does not store its value into the cell (`cell_next`). | yes | `held_link.rs` |
| hd7 | Held exec: `load_held` accepts a load at the entry whose `held` is not a parameter with the home (exec only). | no | `weft-verified ir_held.rs` |
| hm1 | Homes exec: `mirror_homes` keeps the first home of a mirror variable whose pairs do not agree (exec only). | no | `weft-verified ir_held.rs` |
| hm2 | Homes spec: `spec_homes_of` does not give a mirror variable the home of its pairs. | yes | `held_link.rs` (`thm_homes_faithful`, `ex_held_ok_not_vacuous`) |
| hm3 | Homes exec: a held reference that is not a parameter gets the root of its loads (exec only). | no | `weft-verified ir_held.rs` |
| hm4 | Homes exec: a load whose source has no one root keeps the root of the loads before it (exec only). | no | `weft-verified ir_held.rs` |
| hm5 | Homes spec: `spec_fresh_root` does not need each load of the parameter to have a source with the root. | no | `weft-verified ir_held.rs` |
| hm6 | Homes link: `thm_glue_w0301_homes` does not ask for the homes of `mirror_homes` (`spec_homes_of`). | yes | `held_link.rs` (`thm_glue_w0301_homes`) |
| is1 | IR stores exec: `stores_ok` does not check that the mirror explains a store into a load root (exec only). | no | `weft-verified ir_stores.rs` |
| is2 | IR stores exec: `stores_ok` does not check that a binding of a variable with the home of a load root has a store (exec only). | no | `weft-verified ir_stores.rs` |
| is3 | IR stores spec: `spec_stores_ok` does not need a store at a binding of a variable with the home of a load root. | no | `weft-verified ir_stores.rs`, `stores_link.rs` |
| is4 | IR stores: a store that can write each root (`StoreRoot::Any`) hits no root (spec and exec). | yes | `stores_link.rs` (`ex_stores_ok_not_vacuous`) |
| is5 | IR stores: a store through the reference in a variable (`StoreRoot::Via`) hits no root (spec and exec). | yes | `stores_link.rs` (`ex_stores_ok_not_vacuous`) |
| is6 | IR stores link: in an IR trace, a cell with no store and no change of its root does not keep its value (`ir_cell_next`). | yes | `stores_link.rs` (`lemma_cell_next`) |
| is7 | IR stores link: `thm_glue_w0301_stores` does not ask for `spec_stores_ok`. | yes | `stores_link.rs` (`thm_glue_w0301_stores`) |
| ac1 | IR stores: a node right after any node counts as a node right after a call (`spec_after_call`, spec and exec). | no | `weft-verified ir_stores.rs`, `stores_link.rs` (`ex_after_call_not_vacuous`) |
| ac2 | IR stores: a `Write` counts as a call that can change the storage of a root (`spec_call_touches`, spec and exec). | yes | `stores_link.rs` (`ex_after_call_not_vacuous`) |
| ac3 | IR stores exec: `after_call` accepts the entry node (exec only). | no | `weft-verified ir_stores.rs` |
| ac4 | IR stores link: in an IR trace, a binding right after a call does not put its value into the cell (`ir_cell_next`). | yes | `stores_link.rs` (`lemma_cell_next`) |
| is8 | Held link: `lemma_cell_inv` does not ask that a load reads the root. | yes | `held_link.rs` (`lemma_cell_inv`) |
| vi1 | Store variables exec: `via_ok` does not check that a store through a variable hits each root that the facts change (exec only). | no | `weft-verified ir_stores.rs` |
| vi2 | Store variables exec: `change_roots` records no root that the facts change (exec only). | no | `weft-verified ir_stores.rs` |
| vi3 | Store variables exec: `via_ok` accepts a store through a variable at a node that is not in the mirror (exec only). | no | `weft-verified ir_stores.rs` |
| vi4 | Store variables: `spec_via_ok` and `via_ok` do not need that a store through a variable hits the roots that the facts change (spec and exec). | no | `weft-verified ir_stores.rs`, `stores_link.rs` |
| vi5 | Store variables spec: `spec_change_row` does not compare the node of the facts with the mirror node. | no | `weft-verified ir_stores.rs` |
| vi6 | Store variables link: in a fact trace, a store through a variable can write each root (`fact_hits`). | yes | `stores_link.rs` (`lemma_fact_store_at`) |
| vi7 | Store variables link: `thm_glue_w0301_via` does not ask for `spec_via_ok`. | yes | `stores_link.rs` (`thm_glue_w0301_via`) |
| ow1 | Owner homes exec: `home_owned` accepts an owner row of another root than the home (exec only). | no | `weft-verified ir_held.rs` |
| ow2 | Owner homes exec: `home_owned` accepts a home with no owner row (exec only). | no | `weft-verified ir_held.rs` |
| ow3 | Owner homes exec: `homes_owned` does not check that each pair has a variable of the facts (exec only). | no | `weft-verified ir_held.rs` |
| ow4 | Owner homes spec: `spec_home_owned` lets a variable that the facts own have no home or another home. | no | `weft-verified ir_held.rs`, `homes_link.rs` |
| ow5 | Owner homes link: `thm_glue_w0301_owned` does not ask for `spec_homes_owned`. | yes | `homes_link.rs` (`thm_glue_w0301_owned`) |
| ow6 | Owner homes link: `thm_homes_owned` does not ask that the homes come from the pairs (`spec_homes_of`). | yes | `homes_link.rs` (`thm_homes_owned`) |
| ow8 | Owner homes spec: `spec_owner_row` does not compare the variable of the row. | no | `weft-verified ir_held.rs`, `homes_link.rs` |
| ow9 | Owner homes link: `owned_home` has no home for a new parameter of the glue (`spec_fresh_root`). | yes | `homes_link.rs` (`thm_homes_owned`) |
| ow11 | Owner homes: `borrow_one` of the certificate does not run `homes_owned` (exec only). | no | `weft-verified cert.rs` |
| hx1 | Exact homes exec: `mirror_homes` skips the pairs with no home (the old `named_pairs` relaxation; exec only). | no | `weft-verified ir_held.rs` |
| hx2 | Exact homes spec: `spec_pairs_agree` lets a pair with no home agree with a pair with a home. | no | `weft-verified ir_held.rs` |
| hx3 | Exact homes spec: `spec_homes_of` gives the home of a pair only when the pair has a home. | yes | `held_link.rs`, `homes_link.rs` (`thm_homes_owned`) |
| hx4 | Exact homes: `spec_borrow_body` of the certificate does not ask that the homes come from the pairs (`spec_homes_of`). | yes | `cert_link.rs` |
| hx5 | Exact homes link: `thm_homes_owned` does not give that a variable of the facts with no owner row has no home. | yes | `homes_link.rs` (`thm_glue_w0301_owned`) |
| sp1 | Spared values: `spec_live_ok` asks for no abort point at a node that can abort, for any value (spec only). | yes | `eff_refine_link.rs` (`lemma_one`) |
| sp2 | Spared values: `live_ok` skips the abort point of a value with `on abort` instead of a spared value (exec only). | no | `weft-verified eff_refine.rs` |
| uw1 | W0602: the abort rule ends a value only with a move, not with `unwound_at` (exec only). | no | `weft-verified flows_linear.rs` |
| uw2 | W0602: `spec_abort_live` without `!unwound_at(V, P)` (spec only). | no | `weft-verified flows_linear.rs`, `eff_refine_link.rs` |
| uw3 | W0602: the rule of before (`abort_unhandled` does not read `unwound_at`, spec and exec), with the effects glue validation of now (no abort point for a value that the node ends with no move). | yes | `eff_refine_link.rs` |
| rn1 | Renews: `moves_violations` takes the gen nodes of `moved` from `moved_at`, also at a node of `renews_at` (exec only). | no | `weft-verified flows_moves.rs` |
| rn2 | Renews: `spec_move_gen` without `!renews_at(V, P)` (spec only). | no | `weft-verified flows_moves.rs`, `eff_refine.rs` |
| rn3 | Renews: `linear_violations` reports an overwrite of a live value also at a node of `renews_at` (exec only). | no | `weft-verified flows_linear.rs` |
| rn4 | Renews: `spec_overwrite_at` without `!renews_at(V, P)` (spec only). | no | `weft-verified flows_linear.rs`, `eff_refine.rs` |
| rn5 | Renews: the rule `overwritten` of before (no `!renews_at`, spec and exec), with the effects glue validation of now. | yes | `eff_refine_link.rs` |
| rn6 | Renews: the effects glue validation asks for an `Acquire` of a live slot at each overwrite, also at a node of `renews_at` (exec only). | no | `weft-verified eff_refine.rs` |
| rn7 | Renews: the effects glue validation takes the gen nodes of `moved` of a continuation from `moved_at`, also at a node of `renews_at` (exec only). | no | `weft-verified eff_refine.rs` |
| rn8 | Renews: `minus` keeps each pair of the first list, also a pair of the second list (exec only). | no | `weft-verified flows.rs` |
| fk1 | F16 spec: the mirror rule of `capture` does not need `k` (`v_instr_ok`). | yes | `eff_link.rs` (`lemma_instr`), `eff_examples.rs` (`ex_capture_after_resume_rejected`), `eff_refine_link.rs` |
| fk2 | F16 spec: the state after a `capture` keeps a `once` `k` (`v_post`). | no | `weft-verified eff_embed.rs`, `eff_link.rs` (`lemma_post`) |
| fk3 | F16 embedding: `e_instr` maps a `capture` of the mirror to a `resume` of the model. | yes | `eff_link.rs` |
| fk4 | F16 exec: `eff_check` accepts a `capture` with no `k` (exec only). | no | `weft-verified eff_embed.rs` |
| fk5 | F16 validation: a `return` counts as a use of a continuation, as a `resume` and a `capture` do (`spec_k_use`; spec only). | yes | `eff_refine_link.rs` (W0501) |
| rc1 | B1rc: a borrow through a handle needs a group of the handle, but its path can be empty (`spec_has_handle`, `has_handle`; spec and exec). | yes | `rc_link.rs` |
| rc2 | B1rc: only a group that is not a wildcard group is the root group of a handle (`spec_cell`, `is_cell`; spec and exec). | yes | `rc_link.rs` |
| rc3 | B1rc: a node that is not a borrow through a handle can free a group root (`spec_plain`, `plain`; spec and exec). | yes | `rc_link.rs` |
| rc4 | B1rc: a handle can be a group root (`spec_rc_ok`, `rc_ok`; spec and exec). | yes | `rc_link.rs` |
| rc5 | B1rc: a borrow through a handle can borrow from any local (no `x == spec_hroot(rc, h)`; spec and exec). | yes | `rc_link.rs` |
| rc6 | B1rc: a move of a variable that the root of a borrowed handle owns is not a move of the handle (`spec_moves_handle`; spec only). | yes | `rc_link.rs` (`ex_rc_moves_not_vacuous`) |
| rc7 | B1rc: `rc_moves_ok` does not look at the moved variables (exec only). | no | `weft-verified ir_rc.rs` |
| rh1 | B1rc: a reference to a handle itself can have a wildcard group (`spec_cell_arg`, `cell_arg`; spec and exec). | yes | `rc_link.rs` (`lemma_cell_set`) |
| rh2 | B1rc: a reference to a handle itself can have a group below the root of the handle (`spec_cell_arg`, `cell_arg`; spec and exec). | yes | `rc_link.rs` (`lemma_cell_set`) |
| rh3 | B1rc: `cell_call` accepts a shared argument that is a reference to the handle (exec only). | no | `weft-verified ir_rc.rs` |
| rh4 | B1rc: a move of a borrowed handle is in B1rc at each node that is not a `Call` (`spec_cell_call`; spec only). | no | `weft-verified ir_rc.rs`, `rc_link.rs` |
| ru1 | Track P `rups`: `v_handle_ok` does not need a quiet body for a clause with `rups` (spec only). | yes | `eff_link.rs` (`lemma_instr`, `Handle`) |
| ru2 | Track P `rups`: `v_quiet_body` lets a successor of a perform be any node (spec only). | no | `weft-verified eff_embed.rs` (the exact postcondition of `quiet_body`), `eff_link.rs` (`lemma_quiet_body`) |
| ru3 | Track P `rups`: the `Resume` rule of `v_instr_ok` does not need the indexes of `rups` in the environment (spec only). | yes | `eff_link.rs` (`lemma_instr`, `Resume`) |
| ru4 | Track P `rups`: at a `resume`, `spec_abort_point` counts the whole environment, not only the effects that the `resume` passes up (spec and exec). | yes | `eff_refine_link.rs` (W0602) |
| ru5 | Track P `rups`: at a `resume`, `spec_copy_point` counts the whole environment (spec and exec). | yes | `affine_link.rs` (`lemma_no_live_copy`) |
| ks1 | Track P kept slots: `v_perform_ok` spares a value in a kept slot at a perform through any capability (spec only). | yes | `eff_link.rs` (`lemma_instr`), `eff_refine_link.rs` |
| ks2 | Track P kept slots: `v_call_ok` does not need a stop capability of the callee to be one of the caller (spec only). | yes | `eff_link.rs` (`lemma_instr`) |
| ks3 | Track P kept slots: `v_handle_ok` does not need inert clauses for the handler of a stop capability (spec only). | yes | `eff_link.rs` (`lemma_instr`) |
| ks4 | Track P kept slots: `spec_abort_point` counts a call that passes up only stop capabilities also for a kept slot (spec and exec). | yes | `eff_refine_link.rs` (W0602) |
| ks5 | Track P kept slots: the first perform of a cancel can be through a stop capability (`spec_aborts_first`, spec and exec). | yes | `eff_refine_link.rs` (task loss) |
| ks6 | Track P kept slots: `kept_abortable` accepts a value with no `on abort` in a slot that is not kept (exec only). | no | `weft-verified eff_embed.rs` |
| ks7 | Track P kept slots: `v_clause_ok` allows stop capabilities in a clause (spec only). | yes | `eff_link.rs` (`lemma_instr`) |
| nr1 | Track P near capabilities: `v_handle_ok` does not need clauses that start with `resume` for a near body (spec only). | yes | `eff_link.rs` (`lemma_instr`, `Handle`) |
| nr2 | Track P near capabilities: `v_call_ok` lets a call call a near block (spec only). | yes | `eff_link.rs` (`lemma_instr`, `Call`), `eff_refine_link.rs` |
| nr3 | Track P near capabilities: `v_clause_ok` lets a clause be a near block (spec only). | yes | `eff_link.rs` (`lemma_instr`, `Handle`) |
| nr4 | Track P near capabilities: `v_near_cap` holds for each capability of a near block, not only the last one (spec only). | yes | `eff_link.rs` (`lemma_instr`, `Perform`) |
| nr5 | Track P near capabilities: `v_near_clauses` does not need a `resume` at node 0 of each clause (spec only). | yes | `eff_link.rs` (`lemma_instr`, `Handle`) |
| nr6 | Track P near capabilities: `instr_ok` spares a value at a once perform through any capability of a near block (exec only). | no | `weft-verified eff_embed.rs` |
| nr7 | Track P near capabilities: `spec_eff_ok` lets `main` be near (spec only). | yes | `eff_link.rs` (`lemma_eff_check`) |
| nr8 | Track P near capabilities: `near_clauses` does not look at node 0 of a clause (exec only). | no | `weft-verified eff_embed.rs` |
| nr9 | Track P near capabilities: `e_code` keeps `goto 1` at pc 0 of a block that starts with `resume` (link only). | yes | `eff_link.rs` (`lemma_instr`, `Handle`) |
| nr10 | Track P near capabilities: `e_targets` sends an edge to node 0 of a block that starts with `resume` to pc 1, after the `resume` (link only). | yes | `eff_link.rs` (`lemma_edge_target`) |
| tc1 | Certificates: `borrow_one` gives `Proved` with no `via_ok` (exec only). | no | `weft-verified cert.rs` |
| tc2 | Certificates: `borrow_one` gives `Proved` when `ir_rest` fails (exec only). | no | `weft-verified cert.rs` |
| tc3 | Certificates: `borrowing_cert` checks the gen sets only before the prune step (exec only). | no | `weft-verified cert.rs` |
| tc4 | Certificates: `borrowing_cert` has no `ir_same_verdict` (exec only). | no | `weft-verified cert.rs` |
| tc5 | Certificates: `borrow_one` gives no homes with `Proved` (exec only). | no | `weft-verified cert.rs` |
| tc6 | Certificates: `borrow_one` has no `rc_moves_ok` (exec only). | no | `weft-verified cert.rs` |
| tc7 | Certificates: `borrow_one` has no `held_ok` (exec only). | no | `weft-verified cert.rs` |
| tc8 | Certificates: `borrowing_cert` accepts a component with no body (exec only). | no | `weft-verified cert.rs` |
| tc9 | Certificates: `effects_cert` gives `Proved` with no `eff_moves_rest` (exec only). | no | `weft-verified cert.rs` |
| tc10 | Certificates: `effects_cert` gives `Proved` when `eff_rest` fails (exec only). | no | `weft-verified cert.rs` |
| tc11 | Certificates: `eff_cover_of` adds the nodes of each body, also of a body with a map (exec only). | no | `weft-verified cert.rs` |
| tc12 | Certificates: `maps_fit` does not check that body `k` has map `k` (exec only). | no | `weft-verified cert.rs` |
| tc13 | Certificates: `effects_cert` accepts a component with no body (exec only). | no | `weft-verified cert.rs` |
| tr1 | `ret_missing` does not check the anchor of an `InvokeRet` (exec only). | no | `weft-verified ir_embed.rs` |
| tr2 | `spec_anchor_cap_one` does not look at the mutable captured references (spec and exec). | yes | `embed_link.rs`, `stores_link.rs` |
| tr3 | `spec_ret_node_ok` does not check the anchor of an `InvokeRet`. | yes | `embed_link.rs` |
| tr4 | `spec_ret_node_ok` does not compare the group of the result of an `InvokeRet` with the group of the destination. | yes | `embed_link.rs` |
| tr5 | `spec_no_cell` lets an `InvokeRet` borrow through an `Rc` handle (spec and exec). | yes | `rc_link.rs` |
| tr6 | `instr_groups_ok_m` drops `ret_ok_m` for an `Invoke` with a result. | yes | `multi_link.rs` |
| tr7 | `instr_groups_ok_m` does not put the group of the result of an `Invoke` in the groups of its destination. | yes | `multi_link.rs` |
| tr8 | `embed_instr` gives an `InvokeRet` no result. | yes | `embed_link.rs`, `held_link.rs` |
| cf4 | B2+ spec and exec: a captured reference is in the list of a wide closure value with a shared flag in place of a mutable one (`spec_cap_in`, `cap_in`). | yes | `embed_link.rs` |
| cf5 | B2+ spec and exec: an `InvokeRet` can run a wide closure value (`spec_kinds_ok`, `kinds_ok`). | yes | `embed_link.rs` |
| cf6 | B2+ spec and exec: a `CopyClo` can copy a wide closure value into one that is not wide (`spec_kinds_ok`, `kinds_ok`). | yes | `embed_link.rs` |
| cf7 | B2+ spec and exec: a `JoinClo` can join a wide closure value into one that is not wide (`spec_kinds_ok`, `kinds_ok`). | yes | `embed_link.rs` |
| cf8 | B2+ spec and exec: the list of a closure value that is not wide only needs to cover the list that a `MkClosure` gives it (`spec_cap_sub`, `cap_sub`). | yes | `embed_link.rs` |

## What stays only tested

* The IR rules V1 to V7 and V12 are verified, on mirrors of the body. The
  edge rules V1, V2, V3 and V7 are verified (`ir_wf::edge_errors`; vacuity
  guard `ex_edges_wf_not_vacuous`). The cell rules V4, V5 and V6 are
  verified (`ir_cells::cell_errors`; vacuity guard
  `ex_cells_ok_not_vacuous`); the lemma `ir_cells::lemma_use_has_cell`
  gives V4 on each path. The must analysis that gives the states of the
  roots stays unverified: `cell_errors` checks its states, so a wrong state
  is an error (`Rule::CellState`), not a wrong pass. V5 and V6 are checked
  against the must state, so they find a second `Live` or a cell at an exit
  only when it is there on each path. V12 is verified
  (`ir_temps::temp_errors`; vacuity guard `ex_temps_ok_not_vacuous`).
* The mirrors that `weft_ir::verify` builds for `ir_wf`, `ir_cells` and `ir_temps` (the
  successors, the cell operations of each statement and the flags of the
  locals).
* The fact generation in sema (`crates/weft-sema/src/body/`): `points_into`,
  `mutates_at`, `rebound_at`, `uses` and `cfg_edge`. The link takes them as
  hypotheses (`facts_ok`, `bound_before_use`). The sema unit tests, the corpus
  diagnostics and the lints of `crates/weft-check/tests/hypotheses.rs` test
  them. For a body whose mirror passes `ir_embed::embed_errors`, L2-IR makes
  them lemmas (track P stage P4). The glue that builds the mirror
  (`factgen::embed`) is not verified. At a call it takes the arguments and
  their `is_mut` flags from `uses` and `mutates_at`, so for calls the check
  proves that the facts agree with a B1 call, not that they are the effects
  of the callee. The fragment rule of the glue is not verified either: a
  body out of the fragment has no proof.
* The anchor of a call result. The glue (`factgen::embed::call_ret_instr`)
  takes the root of the longest argument above the result as the anchor. The
  check proves that this anchor is not killed, not that the callee resolves
  the result from it (the summaries give the places of the result).
* Parts of the glue in `crates/weft-check/src/rules.rs`. The W0301
  decision is verified (`w0301_search::errors`, L-search): the gen sets, the
  sharing of the witnesses and of the searches, and the searches. These parts
  stay unverified: the hints (the ranks, `Ctx::region`; they change only the
  work) and the evidence (which witness the diagnostic names). The row form,
  the typed errors and the cover of the verdict are verified (L-rows); the
  names of the fields, the copies of the records into the tables and the keys
  of the cover stay glue.
* The places of sema in the B3 link. `thm_rule3_layout_sound` reads model
  places through a decoding of steps. The link does not prove that sema
  builds those exec places.
* A reference with more than one place. The checker allows a list of places
  per reference. The B1 model has one group per reference.
* Stability that does not come from the type.
* Closures, handlers and continuations in the dataflow link. L2
  (`thm_lfp_annotation_checks`) excludes `MkClosure` and `Invoke`; L2-clo
  (`thm_lfp_annotation_checks_c`, track P stage P8) covers them, and copies
  and call arguments of closure values, but not a one-shot `Invoke` (a
  `resume`), an `Invoke` or a `CallClo` with a result, or a closure value that
  is stored, captured or returned. The `gen` of the link has no effect
  footprints (`performs_at`, `footprint`): the glue gives the effects of a
  run as the mutable arguments of its node.
* `spec_overlaps` and `spec_within` have a model meaning only in the
  soundness directions, and `within` only with `same_stab` (see "L1b.
  Limits"). No model theorem uses the signature cover (W0703, W0312) or the
  stated places (W0203, W0204, W0605).
* The other analyses that use `propagate`: moves, linear liveness, `multi`.
  The effects model has its own checker. L4 links a mirror of the effects
  fragment to it (see "L4" below), but no code makes the mirror from the
  facts of these analyses yet.
* The interpreter glue around the exec records. `consume_lin`
  (`crates/weft-interp/src/machine/exec.rs`) is one call of
  `consume_or_fault` (`consume_fault_linked`), and a fault is its result.
  `unwind_lin` (`machine/effects.rs`) is one call of `unwind`
  (`unwind_linked`), and a fault is its `Err`. The glue that is not proved:
  the search for the record of a value (a linear struct by its id, a task
  handle by the task), a value with no record (no fault, no `on abort`), and
  the fault text. Tests in `crates/weft-interp/tests/guards.rs` check the
  faults.
* The map from exec records to model records. Rust's affine types make
  each record once, with `new` or `fork_multi`. The link does not prove that
  the interpreter gives each `Clause` frame its own record, that a value
  with a linear record keeps its id in a copy (the model shares the
  resource), or that no code writes a field of a record.
* `modes.rs`.

# Traceability

This matrix connects each rule of `docs/design.md` and each guarantee of the ADRs to the
parts that enforce it: the spec rule in `spec/weft.dl`, the check in sema
(`crates/weft-sema`), the part of the reference interpreter (`crates/weft-interp`), the
tests and the proofs. It is plan item W10.

How to read it:

- **Spec** names the sink relation of `spec/weft.dl` and its code. The production
  checker (`crates/weft-check/src/rules.rs`) has the same rule. The agreement tests
  compare the two on every corpus body and on random fact sets, with the evidence of
  W0301 and W0405 (ADR 0002). `weft check --explain` prints the derivation of each
  violation, linked to its diagnostic.
- **Sema** names the module that emits a code or the facts. A code that only sema
  emits has no spec rule.
- **Interp** names the run-time part. "Oracle" means the checks of
  `crates/weft-interp/src/oracle.rs` (ADR 0010), which the interpreter program tests
  and the corpus runs turn on.
- **Tests** names corpus programs (`tests/programs/NN_*.wf`, by number), interpreter
  programs (`crates/weft-interp/tests/programs/*.wf`, by name) and test files.
- **Proof** names a theorem of `proofs/` or a verified function of
  `crates/weft-verified`. "None" means that only tests cover the rule.
- **Status** says what is not enforced, with the ADR that records it.

The first version of this file came from section (1) of the fidelity review of round 2.
Review stage S5b brought it up to date. The last sections list the round 2 changes, the
S5b and S5c changes and the round 3 changes. The section "Core IR acceptance targets"
lists the rules that stay open until the core IR, with a target file for each one. The
corpus numbers are unique (`corpus_numbers_are_unique`); S5b gave new numbers to four
files that shared a number (`52_raw_pointers`, `53_overwritten`, `54_stealable`,
`55_alias_in_one_task`).

## Core IR: each rule to its template and summary part (ADR 0012, plan stage C3)

From plan stage C3, the `ir` pipeline gives the facts. Plan stage R3 removed the old
fact pipeline. The tables above name the modules of the old lowering (`body/`) in the
column **Sema** as a record of the old pipeline. This table gives, for each
rule of the spec, the part of the `ir` pipeline that gives its facts:

- **Templates** names the functions of `crates/weft-sema/src/factgen/` that emit the
  input facts of the rule at a statement or a terminator of the IR (`templates.rs`,
  `handlers.rs` for handlers and clauses, `generic.rs` for type parameters,
  `holders.rs` for holders and slots, `nodes.rs` for the graph). A name with no module
  is in `templates.rs`.
- **Summary part** names the part of a summary (`crates/weft-sema/src/analysis/`,
  `docs/ir.md` 6.7) that carries the input facts across a call. The relation table
  `RELS` (`factgen/rels.rs`) has one row for each input relation; "none" means that the
  relation stays in its body, with the reason of its row.

| Rule (code) | Sink relation | Input relations | Templates | Summary part |
| --- | --- | --- | --- | --- |
| W0301 | `error` | `points_into`, `mutates_at`, `owner`, `moved_at`, `moved_part`, `scope_end`, `releases_at`, `lends_mut`, `writes_via`, `uses`, `rebound_at`, `cfg_edge` | `entry`, `closure_entry`, `assign` (`whole`, `part`, `through`, `element`), `call` and `emit_apps` (the summary at a run node, `analysis::apply`), `ret`, `dead`, `unwind_value`; `handlers::copy_node`, `handlers::copy_part`, `handlers::continuations`; `holders::finish_parts`; `nodes::block_edges`, `nodes::splice` | `ret` (`points_into`), `muts` (`mutates_at`), `frees` (`moved_part`, `releases_at`), `lends` (`lends_mut`), `uses_moves` (`uses`, `moved_at`), `rebinds` (`rebound_at`), `only_self` (`writes_via`) |
| W0302 | `use_after_move` | `moved_at`, `uses`, `rebound_at` | `moved`, `operand_moves`, `dup_moves`, `call_value`, `assign` | `uses_moves`, `rebinds` |
| W0303 | none (a Rust check of the builder) | none | `irbuild::place::read_place`, `pattern::bind_how` (a move through a reference: the body has no IR, `NoIr::MoveThroughRef`); `irbuild::values::once_reads` (a copy of a `once` closure behind a reference); plan stage R0i-b | none |
| W0304 | `use_before_set` | `unset_at`, `empty_at`, `rebound_at`, `uses` | `uninit`, `relocate`, `entry`, `closure_entry`, `whole`, `part` | `uses_moves`; `unset_at` and `empty_at`: none (a variable of this body only) |
| W0312 | `alias_conflict` | `call_mut`, `call_arg` | `perform`, `call`; `handlers::perform_local` | `muts`, `reads` |
| W0203 | `arg_outside` | `arg_at`, `param_in` | `call` (`analysis::apply`: the checks of one call node) | none (a check of one call node) |
| W0204, W0605 | `ref_outside` | `ref_at`, `ref_in` | `ret`, `place_field`, `literal_fields`; the store form of W0204 is a Rust check (`handlers.rs`, `alpha.rs`) | none (a check of one stated place) |
| W0401, W0403 | `nonportable_capture`, `shared_mut_capture` | `task`, `captures`, `nonportable`, `mut_through`, `kept` | `spawn`, `fork`, `task_start`, `task_captures` | `tasks` |
| W0402 | `shared_mutation` | `mutates_at`, `shared_root` | `assign`, `call` | `muts`; `shared_root`: none (static, `decls.rs`) |
| W0405 | `task_conflict` | `spawned_at`, `joined_at`, `task_reads`, `task_writes`, `opaque`, `mutates_at`, the frees of W0301 | `spawn`, `fork`, `join`, `detach`, `scope_wait`, `task_start`, `task_ends`, `call_tasks`, `wait_tasks` (issue #50) | `tasks` (also the waits of a callee at a perform) |
| W0406 | `not_uniq` | `uniq_param`, `arg_aliased` | `call` (`analysis::apply`) | `uniq_needs` |
| W0501, W0502 | `use_after_move` of a continuation or a `once` closure | `moved_at`, `uses`, `once_var` | `handlers::resume`, `call_value`, `once_copied_out`, `dup_args`, `mark_fn_once`, `given_out`; W0502 for a place of plain data: `irbuild::values::once_into_plain` (plan stage R0i-b) | `uses_moves`, `runs` |
| W0503 | `live_across_multi` | `multi_at`, `clause_multi`, `performs_once_at`, `body_multi`, and the liveness of W0601 | `perform`, `handlers::handle_main`, `handlers::continuations`, `generic::held_across`, `given_out`, `held_like_call` | `multi`, `runs` (`after`, `again`), `holds` |
| W0601 | `unconsumed`, `overwritten` | `linear`, `rebound_at`, `moved_at`, `rest_linear`, `empty_at`, `overwrites`, `scope_end` | `assign`, `moved`, `dead`, `ret`, `end_frames`, `gets_linear`, `mark_fn_linear`; `generic::dropped_value` | `uses_moves`, `drops`; `overwrites`, `rest_linear`, `scope_end`: none (this body only) |
| W0602 | `abort_unhandled` | `may_abort`, `has_on_abort`, `spared_at`, `unwound_at` | `call`, `perform`, `assert`, `join`, `fork`, `unwind_value`, `unwind_exit`; `handlers::spare` | `aborts`, `holds`; `spared_at`: none (computed at each node) |
| W0604 | `moved_immovable` | `immovable`, `moved_at` | `moved` | `uses_moves` |
| W0702 | `unauthorized_effect` | `performs_at`, `footprint`, `declared_effect`, `escapes_at`, `resumes_at` | `perform`, `spawn`, `fork`, `join`, `scope_main`; `handlers::perform_local`, `handlers::resume` | `performs` |
| W0703 | `unauthorized_mut` | `mutates_at`, `declared_mut` | `assign`, `call` | `muts` |
| W0705 | `arg_effect_outside` | `fn_arg_effect`, `param_effect` | `fn_arg_effects` | none (a check of one call node) |
| W0801, W0802, W0803, W0805 | `root_handler_in_lib`, `sim_in_lib`, `embedded_effect`, `unhandled_effect` | `handler`, `std_effect`, `library`, `sim_root`, `sim_run_at`, `no_runtime` | `sim_run`; `decls.rs` | `runs` (`sim_run_at`); the others: none (static) |

Checks in Rust over the analysis (`docs/ir.md` 6.9; ADR 0012, gap 8): W0313 and W0314
(`factgen/checks.rs`, `task_w0314`), the store form of W0204. Effect inference and
W0701, W0706: `analysis/callgraph.rs` (the fixpoint over the summaries) and
`analysis::sig::to_effect_sig`. W0704 and W0707 are not reported in the `ir` pipeline.
The interpreter runs the IR (`crates/weft-interp/src/compile_ir.rs`, ADR 0010).

## Places and mutation (design: "Places and mutation", ADR 0003)

| Rule | Spec | Sema | Interp | Tests | Proof | Status |
| --- | --- | --- | --- | --- | --- | --- |
| A reference type includes its place | `points_into`; `arg_outside` (W0203) and `ref_outside` (W0204 with a stated place, W0605), with `inside_stated` | `arg_at`, `param_in` at a call (`body/call.rs`); `ref_at`, `ref_in` at a return and a place field (`body/stmt.rs`, `body/expr.rs`); the other forms of W0204 at a return and a store (`body/stmt.rs`, `body/oprefs.rs`, `body/expr.rs`) | references are a cell and a path (`heap.rs`) | 12, 35, 73, 91, 95, 101, 110, 116, 117 | `places::within` (verified) for W0203, W0204 and W0605 | yes; the forms of W0204 with a root that ends stay in sema (ADR 0002) |
| A function declares the places that it mutates | `unauthorized_mut` (W0703) | the signature rows (`program.rs`), inference (`infer.rs`) | none | 13, 20, 28, 100 | none | yes |
| `mut(p)` invalidates strictly inside `p`, through an unstable step | `invalidated_at` (rule 3) | `mutates_at` facts, step stability from the type (`props.rs`, `program.rs`) | oracle: a freed cell, a moved `Vec` buffer | 01, 02, 30, 35, 76 | `places::invalidates` (verified); link L1 `thm_lkills_implies_invalidates`, `thm_invalidates_exact_typed`; borrowing B1, B3 | yes |
| References to `p` and into stable parts survive | the same rule | the same facts | none | 01, 30 | `lemma_no_self_invalidation`, `lemma_stable_suffix_survives` | yes |
| The use of an invalidated reference is an error | `error` (W0301) | `uses`, `rebound_at`, `cfg_edge` (`body/`) | oracle: dangling references, dead locals | 02, 05, 05b, 37, 76, 100, 101 | `dataflow::propagate` (verified); link L2 `thm_w0301_no_ub` (hypotheses `facts_ok`, `bound_before_use`) | yes; `ret_ok` is false for the `in` form (`proofs/link/README.md`) |
| A move or the end of an owner frees what it owns | `frees_at`, `owner`, `moved_part`; a move of a part invalidates each reference that overlaps the part (`invalidated_at` with `overlaps`) | `body/drops.rs`, `body/stmt.rs` | `heap.rs` `end_cell`, `drop_value`; an abort path ends the cells of the frames that it unwinds (`end_cell_value`) | 29, 31, 32, 34, 127, 152 | none | yes; a reference to the whole value is invalid after a part move, also for a read of another part (ADR 0003) |
| The value of a frame leaves it after the end of the frame | the facts of the tail move and of the hidden variable (`error`, `use_after_move`, `task_conflict`, `abort_unhandled`) | `frame_value_start`, `frame_value_end` (`body/stmt.rs`): the tail of a scope body, a handled body and a clause moves inside the frame; the temporaries of these frames end at their end; a `multi` handled body moves its tail in each run (`handled_again`) | a scope body, a handled body and a clause are code frames of their own | 150, 151 | none | yes (round 3, O3-1, O3-14, O3-2, O3-3) |
| A value is not used after a move | `use_after_move` (W0302) | `moved_at` | fault "used after it was moved"; oracle: a display of a moved value | 04, 04b, 110, 127, 150 | none | yes |
| A place gets a value before a use | `use_before_set` (W0304, one error for each variable) | `unset_at`, `empty_at`; the place fields of each full type (`Lower::place_paths`) | fault "used before it has a value" | 75, 89, 112, 154 | none | yes |
| Arguments of one call do not alias a mutated argument | `alias_conflict` (W0312) | `call_mut`, `call_arg` (`body/call.rs`) | none | 12, 38, 41, 55 | `places::overlaps` (verified) | yes; the `in` form allows the alias (ADR 0005) |
| Places and `mut` are inferred in bodies and stated in public signatures | `unauthorized_mut` | W0701 (`body/stmt.rs`), `infer.rs` | none | 13, 28, 43, 90 | `places::within` (verified) | yes; a row with only pass-through parameters has nothing to state (90) |
| `mut(w..)` means anywhere inside `w` | `wild_at` | `mut(p..)` is `mut(p)` plus held places (`program.rs`) | none | 35, 102, 103 | `lemma_deeper_mutation_weaker` | yes |
| Roots: a local, a parameter, a global | the roots of the facts | locals, parameters, `rc` groups | none | 01 | none | no globals in Phase 1 (ADR 0003) |
| The facts of sema are complete | none | `body/` | none | the sema unit tests, the corpus diagnostics, `crates/weft-check/tests/hypotheses.rs` (`bound_before_use`, `no_gen_kill`) | none | tested only (`proofs/link/README.md`, the glue and its hypotheses) |

## Modes and threads (design: "Modes and threads", ADR 0006)

| Rule | Spec | Sema | Interp | Tests | Proof | Status |
| --- | --- | --- | --- | --- | --- | --- |
| A shared-mutable reference is nonportable | `shared_mut_capture` (W0403), `pinned` | `body/tasks.rs`, `body/caps.rs`; `VarInfo::capture_mode` | a pinned task stays on its worker | 03, 03b, 130, 131, 133 | `modes::{submode, join}` (verified) | yes |
| `fork` and stealable closures are portable | `nonportable_capture` (W0401), `stealable` | the mode marks of captures (`body/caps.rs`) | `is_stealable`; oracle: a stealable task that reaches an `Rc`, a `Weak` or a `Scope` | 03, 03b, 52, 54, 133, 134, 137; `steal` | `modes::{submode, join}` (verified): the join of the capture modes must cross threads | yes |
| Data that several threads see is `shared` or split `uniq` | W0403, W0405 | `body/tasks.rs` | oracle: the race detector | 03, 03b, 08 | B4+ `task_soundness_spawn` proves the access rule with spawn and join; `tasks_link.rs` links the W0405 loop (facts are hypotheses) | partial: reads from several threads need no `shared` (ADR 0006) |
| One mode on each axis; `uniq` and `shared` contradict | none | W0119 (`program.rs`) | none | 50 | none | yes |
| `@ shared` is read-only | `shared_mutation` (W0402) | `body/` | none | 03, 03b, 28, 37, 111 | none | a callback of a higher-order function (ADR 0005) |
| A `@ uniq` parameter gets a unique reference | `not_uniq` (W0406) | `uniq_param`, `arg_aliased` (`body/call.rs`, `body/late.rs` for a closure that runs later) | none | 12, 74, 91, 111 | `modes::submode` (verified) | yes |
| Mode crossing for plain data | the mode flags of the facts | `props.rs`; the uniqueness of a join (`weft_facts::join_uniq`) | none | 03, 03b | `modes::{submode, join}` (verified, used by the checker and sema) | implicit |

## Linear and immovable types (design: "Linear and immovable types", ADR 0007)

| Rule | Spec | Sema | Interp | Tests | Proof | Status |
| --- | --- | --- | --- | --- | --- | --- |
| A linear value is consumed on each normal path | `unconsumed`, `overwritten` (W0601); a move of a part with a linear rest does not end the value (`rest_linear`, `ends_linear`) | `rebound_at`, `moved_at`, `empty_at`, `overwrites`, `rest_linear` (`body/drops.rs` `rest_linear`) | `lifecycle::Linear`; oracle: a linear leak | 04, 04b, 53, 72, 88, 126, 127, 150, 153 | `lifecycle::Linear` (verified); link L3 `consume_linked` | yes; a `Vec` of linear values has no consumer, and a move of an element leaves the other elements (ADR 0007) |
| Live across an abort only with `on abort` | `abort_unhandled` (W0602), also for a linear value that moves into a task where it starts (`spawned_at`, `moved_at`, and a linear capture of the task, `captures`) | `may_abort` (also at the end of a scope that can have a child), `spared_at`, `unwound_at`; `props.rs`: `Task<T>` passes the lack of `on abort` on from `T` | the unwinder (`machine/effects.rs`): the values of the frames, the cells of a closure, the captures of a task (also one that a cancel stops before it starts), and the results of tasks and fork branches that are done | 04, 04b, 37, 63, 124, 151, 153, 161, 162, 163, 400; `abort_closure_cells`, `abort_block_cells`, `abort_task_captures`, `abort_task_result`, `abort_fork_result`, `abort_fork_fail_result`, `abort_cancelled_start`, `abort_handle_late`, `abort_handle_kept`, `abort_handle_given`, `interrupt_nested_unwind`, `abort_paths_on_every_seed` | effects E3 `lemma_capture_rules`; link L3 `unwind_linked` | yes; open until the core IR: a spawn whose handle is not kept, a `fork` with a linear branch value with no `on abort`, a generic body that holds a `Task<T>` across an abort, a generic body whose task closure or fork branch takes a value of a type parameter (ADR 0007) |
| `on abort` runs only in unwinding, with the root handlers | none | W0118 (`program.rs`): the effects; the parameter type with the type parameters of the function in order; no type parameter in `drops` or `holds`; no result that can be linear; no change below a reference that the value holds | `run_on_abort` | 120, 160; `abort_on_abort`, `clause_abort` | effects model: `on abort` is atomic | yes (ADR 0007) |
| No linear value or unique borrow is live across `multi` | `live_across_multi` (W0503) | `multi_at`, `clause_multi`, `performs_once_at`, `body_multi` | a `multi` resume copies the frames | 05, 05b, 39, 124, 125, 300; `multi_choose`, `multi_heap`, `multi_nested_drop` | effects E5 `lemma_capture_rules` | yes |
| A `!Move` value keeps its address | `moved_immovable` (W0604) | `body/stmt.rs` | a cell never moves (`heap.rs`) | 11, 73 | none | yes |
| Only a `!Move` struct holds a reference, and only into `self` (self-referential structs) | `ref_outside` (W0605) for a new value of the field and a struct literal | W0605 for the declaration (`program.rs`); `ref_at`, `ref_in` (`body/stmt.rs`, `body/expr.rs`) | none | 11, 73, 95 | `places::within` (verified) | yes |
| A struct has a finite size | none | W0117 (`program.rs`) | none | 50 | none | yes |
| Task handles are linear | `unconsumed` | the prelude `Task<T>` | the handle is a `Linear` | 14 | none | yes |

## Effects and handlers (design: "Effects and handlers", ADR 0005)

| Rule | Spec | Sema | Interp | Tests | Proof | Status |
| --- | --- | --- | --- | --- | --- | --- |
| Rows after `/`, inferred in bodies, stated in public signatures | `unauthorized_effect` (W0702) | W0701, `infer.rs`, W0704, W0706 | none | 05, 05b, 09, 13, 18, 90 | none | yes |
| A function argument stays inside the row of its parameter type | `arg_effect_outside` (W0705) | `fn_arg_effect`, `param_effect` (`body/call.rs`): a closure, a function item, or a function value whose type states a row | none | 13, 91 | none | yes |
| An effect of another module has a path (`handle a.Note`, `/ util.Note`) | none | `effects::resolve`, W0101 for an unknown effect, W0122 for a private one | `compile.rs` `effect_of` | 141; `effect_paths`; `crates/weft-cli/tests/units.rs` | none | yes (round 2, RR11) |
| An item or a field with no `pub` is private to its module (ADR 0027) | none: a check of names | `Program::visible`, `Program::private_member`, W0122 | none: privacy is not a part of memory safety | 296; `crates/weft-cli/tests/units.rs` | none | yes |
| `pub place name = path` gives a public name to a private place; a `pub` signature names only what its callers see (ADR 0027) | none: name resolution replaces the name with its real path, so the facts have only real places | `export_step`, `Collector::check_exports` (W0123), `Collector::check_audience` (W0122), `public_steps` for messages | none: no exported place at run time | 330; `crates/weft-cli/tests/units.rs` | none | yes |
| Each effect has one identity | the identities in the facts | `effects::identity`; W0107 for a dependency `main` | the same identities | 64, 141; `shadow_log`; `units.rs` | none | yes (round 2, QA5) |
| A bare call reaches its operation | none | `Program::find_op`; W0107 for an operation that a prelude or built-in name hides, and for an ambiguous bare call | the same `find_op` | 142 | none | yes (round 2, RR15) |
| Handlers are lexical | none | the handler stack of the lowering | `find_handler` (the topmost frame) | 05, 05b, 64; `effects_log`, `shadow_log` | effects E4 | yes |
| A perform is a call with the footprint of the handler | `mutates_at` from `performs_at` and `footprint`; `call_arg` (W0312) | `body/call.rs` `perform_op`; W0301 shows the footprint | none | 05, 05b, 41, 85, 86 | borrowing B2 (`resume` and `perform` as calls) | yes |
| Effect polymorphism is silent | none | `infer.rs`; no W0701 for a pass-through row | none | 18, 90 | none | yes |
| Continuations are `once` by default | `use_after_move` of the continuation (W0501) | `body/call.rs` `resume` | `lifecycle::Continuation` | 05, 05b; `once_twice` | `lifecycle::Continuation` (verified); effects E2; link L3 `resume_linked` | yes |
| A continuation does not leave its clause | none | W0313, W0314 | the record ends with its clause | 62, 122 | effects rule 3 | yes; W0313 and W0314 stay in sema (ADR 0002) |
| A clause of `fail` cannot resume | none | W0504 | none | 121 | none | yes |
| Dependency authority, foreign code of a dependency | none | none | none | `units.rs`, `tests/packages/hidden`, `w0901_says_that_only_standard_effects_need_authority` | none | `weft-cli` `package.rs` (W0901, W0902); only the standard effects need authority, and an `extern fn` needs the grant `foreign` |
| Module files (`mod name` loads `name.wf` or `name/mod.wf`) | none | W0903 with no loader (`program.rs`) | none | 96; `crates/weft-cli/tests/modules.rs` | none | `weft-cli` `package.rs` (W0903, W0904, W0905); ADR 0015 |
| A user effect of a dependency needs a handler of the caller | none | the caller names it with a path (`pub` effects only) | none | `units.rs` | none | yes (round 2, RR11) |

## Memory, runtime and concurrency (design: "Memory without a garbage collector", "Concurrency and the async runtime", ADRs 0003, 0006, 0010)

| Rule | Spec | Sema | Interp | Tests | Proof | Status |
| --- | --- | --- | --- | --- | --- | --- |
| `rc` groups: a mutation through a clone is `mut(group)` | `invalidated_at` on group roots | the group roots, handle places (`body/`) | counted cells (`heap.rs`); `leaked_rc` | 20, 33, 87, 116; `rc_cycle` | none | yes |
| `fip` functions update in place | none | W1001 to W1004 (`fip.rs`) | none | 16, 23, 49 | none | yes |
| A GC pointer is a stable step; libraries never need the GC | the step stability of `extern type` | `props.rs`, `program.rs`; W0902 (`weft-cli`) | none | 13; `crates/weft-cli/tests/cli.rs` | none | yes; no GC tier in Phase 1 (ADR 0001) |
| Only binaries and tests install root handlers; an intercept forwards | `root_handler_in_lib` (W0801), `sim_in_lib` (W0802) | `handler`, `clause_performs`, `sim_root`, `sim_run_at` | none | 15, 40, 92 | none | yes |
| `main` and the tests handle each effect that is not standard | `unhandled_effect` (W0805) | `started()`, `std_effect` (`lib.rs`, `body/stmt.rs`) | fault "no handler" | 51, 93; `root_handlers` | none | yes |
| The no-runtime profile | `embedded_effect` (W0803) | `no_runtime()` | `RunOptions::no_runtime` | 19, 19b, 93; `no_runtime_marker`, `task_fail_embedded` | none | yes |
| Scopes are the only way to spawn; children cannot outlive the scope | `joined_at` at the scope end | W0115, `body/tasks.rs` | `scope_wait`, the unwinder cancels children | 07, 14, 61, 132, 150; `scope_join`, `scope_abort` | none | yes |
| Cancellation runs `on abort` | W0602 at scope starts and ends, joins and calls, and at a spawn or a `fork` that moves a linear value into the task | `may_abort`, `spawned_at`, `moved_at` | `check_interrupt`: a cancel waits while an unwinding or an `on abort` function runs (`Machine::defers`), and a failure of a child of a scope below the unwinding waits too (`Machine::live_base`); the unwinder, also for the captures of a task that never started | 63, 131, 151, 161, 163; `cancel_sibling`, `timeout`, `abort_cancelled_start`, `abort_task_captures`, `interrupt_cancel_on_abort`, `interrupt_scope_fail_on_abort`, `interrupt_inside_on_abort` | none | yes |
| A `with_timeout` deadline aborts its block at a suspension point | none | the `raises` part (W0118) | `Machine::expired`, a set of the deadlines that passed; `late_timeout` times out the outermost block on the stack above the innermost unwinding; a block below an unwinding waits for its end, and a block of an `on abort` function times out at once (`Machine::live_base`); a resume is no check: the block gets the value first, and times out at the next check | `timeout`, `timeout_continuation`, `timeout_same_deadline`, `timeout_advance`, `timeout_local_resume`, `timeout_resume_linear`, `interrupt_timeout_on_abort`, `interrupt_inside_on_abort`, `interrupt_clause_value`, `interrupt_wait_clause_value` | none | yes (ADR 0010) |
| Tasks that can run at one time have separate footprints | `task_conflict` (W0405) | `task_reads`, `task_writes`, `spawned_at`, `joined_at` | oracle: the race detector logs each read and write, also a read through a reference in an operand or a callee, with no limit on the records of a cell | 08, 100, 102, 106, 130, 150 | B4+ `task_soundness_spawn` (access-based, spawn and join); L4-tasks `thm_w0405_no_race` links `rules.rs::tasks` | yes |
| Preemption at back-edges | none | none | `Op::BackEdge` | `preempt` | none | yes |
| Work stealing follows the modes | `stealable` | the mode marks | `is_stealable` | 54, 134; `steal` | `modes::{submode, join}` (verified) | yes |
| Foreign calls are `blocking` | the effect rows | the extern default `Blocking` | the blocking pool | 09; `blocking` | none | yes |
| The simulation replaces the root handlers | none | `sim.run` (`body/call.rs`) | `machine/` simulation, lexical, with its own scheduler and its own clock | 10, 135; `sim`, `sim_clocks`, `sim_lexical`, `sim_tasks`, `sim_workers`, `schedules.rs` | none | the network is not simulated (ADR 0010) |
| `main` gets the root capabilities through `env` | none | `Env { fs, net, stdout }` | `env_value` | 06 | none | the clock and the randomness come through the row (ADR 0005) |
| The result of arithmetic fits in its integer type | none | W0102 for a literal; `FnFacts::int_ops` | `Op::CheckInt` | 24; `int_width` | none | yes (round 2, RR14) |

## Syntax and names (ADR 0009, docs/grammar.md)

| Rule | Spec | Sema | Interp | Tests | Proof | Status |
| --- | --- | --- | --- | --- | --- | --- |
| A named argument binds by name where the callee has names | none | `body/args.rs` `order_args`; W0104, W0103 | `call_fn`, `positional_struct`, the order of `FnFacts::arg_order` | 65, 77, 135, 140; `named_args`, `op_named_args` | none | yes (round 2, RR10, RR13) |
| A callee with no names takes no named argument | none | `no_names` (W0104); `t.join` and `t.detach` take no argument (W0103) | none | 140 | none | yes (round 2, RR13) |
| Jumps do not leave a handled body, a clause or a scope | none | W0315, W0111 | none | 60, 80 | none | yes |
| Raw pointers only in foreign signatures, locals and closure parameters | none | W0116 | none | 52 | none | yes |
| Nesting and chain limits; the tools run on a 2 MiB stack | none | none | none | `crates/weft-cli/tests/limits.rs` | none | yes |

## The checker, the spec and the proofs (ADRs 0002, 0004, 0008)

| Guarantee | Where | Tests | Proof | Status |
| --- | --- | --- | --- | --- |
| The checker equals the spec on the facts | `rules.rs` and `spec/weft.dl` | `crates/weft-check/tests/programs.rs` (each corpus body), `agreement_random.rs` | none | yes |
| The evidence of W0301 and W0405 is a derivation of the spec, one for each violation | `crates/weft-check/src/evidence.rs` (probe rules from the spec; the node of W0301 reaches the use as `invalid` says) | the corpus agreement, `evidence_agrees_with_spec`, `each_invalid_use_has_the_first_evidence` (all gen nodes), the evidence unit tests | none | yes (S5b, F7) |
| The diagnostic is the derivation (design: "What the checker rejects") | `Diagnostic::facts`, `bridge::fact_key`, `bridge::body_key` (the key holds the body); `weft check --explain` and `--json` | `each_violation_has_one_diagnostic` (with corpus 94, two bodies with one name), `the_facts_of_two_bodies_with_one_name_have_two_keys`, `explain_links_each_derivation_to_its_diagnostic`, `json_notes_keep_their_lines`, `a_violation_with_no_site_is_still_an_error` | none | yes (S5b, F13); the checks of ADR 0002 that stay in sema have no derivation |
| Each check of places, modes, effects and tasks is a rule of the spec | `spec/weft.dl` | `the_spec_has_the_sinks_and_inputs_of_the_bridge`, `the_rules_of_the_codes_are_the_sinks_of_the_spec` | none | partial: the forms of W0204 with a root that ends, W0313, W0314, W0315, W0502 for a place of plain data, W0504 and W0701 stay in sema, with the reasons in ADR 0002 |
| Each spec rule fires for a corpus body | `spec/weft.dl` | `corpus_exercises_every_rule` | none | yes |
| The exec core computes the spec functions | `crates/weft-verified` | its unit tests | Verus, 67 verified | yes |
| The exec core agrees with the models | `proofs/link` | `cargo xtask check-copies` | Verus, 235 verified (B6) | gaps in `proofs/link/README.md` |
| Group borrowing is sound in its model | `proofs/borrowing` | `cargo xtask verus-mutations borrowing` | B1 to B5, 169 verified | the model gaps in its README |
| Algebraic effects are sound in their model | `proofs/effects` | `cargo xtask verus-mutations effects` | E1 to E5, 122 verified | the model gaps in its README |
| A documented mutation test for each theorem | `proofs/*/mutations/` | the three `run.sh` scripts | none | yes (round 2, FD15) |

## Round 2 changes

The review of round 2 (lenses redteam, quality, oracle, fidelity, interp) gave these
findings. Each row names the stage that changed the tree and where the change is
recorded.

| Finding | Change | Record |
| --- | --- | --- |
| QA10, FD14, QA4, RR1 (QA1), QA7, QA8, QA3, QA6, FD8, QA13 (R2a) | corpus counts, the loop fixpoint and its limit, quadratic paths, the order of `in` places, a write through a wildcard reference, rule r29 in the corpus | ADRs 0002, 0003 |
| OR2, RR7, RR12, OR1, OR3, RR2, FD3, QA11, QA12 (R2b) | captures by value at the closure, late captures, returned closures, repeated callbacks, references in `rc` objects, one W0301 for each use | ADRs 0003, 0005, 0006 |
| FD1 (QA2), FD2, FD4, FD9, FD13, RR3, RR5, RR6, RR8, RR9, OR4, OR6, OR9, IP1, IP4 (R2c) | the effects of `on abort` (W0118), copies of nested `multi` continuations, affine and `!Move` values at `multi`, continuations that leave a clause, `resume` frees, drops of `Vec.clear` and of generic items, `sim_root` | ADRs 0003, 0005, 0007; `proofs/effects/README.md` |
| OR5, OR7, OR8, RR4, IP2, IP3, IP5, IP6, IP7, IP9, IP10, IP11, OR10, FD11 (R2d) | whole-local accesses for W0405, task runs of function parameters, the scope capability, pinned tasks, lexical child failures, lexical simulation | ADRs 0003, 0006, 0010 |
| RR10, RR13 (R2e) | named arguments bind by name in sema and in the interpreter; W0104 for an unknown name and for a callee with no names | ADR 0009 |
| RR11 (R2e) | effect paths in `handle` and in rows, `pub` effects, hints with a name that the user can write | ADR 0005, `docs/grammar.md` |
| QA5, RR15 (R2e) | W0107 for a dependency `main`, for an operation that a prelude or built-in name hides and for an ambiguous bare call; `find_op` searches modules outward | ADR 0005 |
| RR14 (R2e) | the interpreter checks the integer type of each arithmetic result | ADR 0010 |
| OR11 (R2e) | the oracle checks in `weft-interp`, behind `RunOptions::oracle` and `--oracle`, on in the interpreter tests and the corpus runs | ADR 0010 |
| FD5, IP8 (R2e) | the proof READMEs say what tests the facts; `hypotheses.rs` runs the B6 lints on the corpus | `proofs/link/README.md` |
| FD6, FD7 (R2e) | the stale derivation printer sentence goes; the proof counts are the Verus counts | ADR 0009, `docs/grammar.md`, the proof READMEs |
| FD15 (R2e) | mutation scripts for `proofs/borrowing` and `proofs/effects` | ADR 0008 |
| FD12 (R2e) | this file | plan item W10 |
| QA9 (R2e) | `call_fn_as` and `diagnose` split into parts; a type of its own for the mode marks of a capability set | `docs/architecture.md` |
| Review of R2e | W0103 and W0104 for an argument of `t.join` and `t.detach`, which sema lowers; the portability oracle follows the place of a reference; W0107 only for an operation that a prelude or built-in name hides, and at an ambiguous bare call; a note for an effect that a nearer item hides; written effect names only for the effects of a body, and a map for `by_identity`; the mutation scripts need a Verus error count | ADRs 0005, 0008, 0009, 0010 |

## Review S5b changes

| Finding | Change | Record |
| --- | --- | --- |
| F8 | W0203, W0406, W0705, W0802, W0803, W0805 and the stated-place forms of W0204 and W0605 (`ref_outside`) are rules of the spec, with input facts from sema; the other forms of W0204, W0313, W0314, W0315, W0502 for a place of plain data, W0504 and W0701 stay in sema | ADR 0002, `spec/weft.dl`, corpus 91, 92, 93, 95 |
| F9 | the checker and sema use `modes::{submode, join}` for W0401, W0403, W0406, `pinned` and the uniqueness of joined values, branch states and closure captures | ADRs 0004, 0006, `crates/weft-verified/README.md` |
| F7 | the agreement compares the evidence with the spec, also the reach of the node of W0301 to the use; a guard for the sinks and inputs of the bridge | ADR 0002 |
| F13 | W0301 at a perform, or at a call that performs, shows the footprint of the handler; JSON notes keep their lines; each derivation names the diagnostic of its own body; no W0701 for a row with only pass-through parameters | `docs/architecture.md`, corpus 90, 94 |
| Diagnostics | W0704 names each inferred part (`infer::PARTS`); one W0304 for each variable, with a note for each later read in a clause; W0801, W0702, W0803 and W0805 name the standard effect when a user effect has its name; W0901 says that only standard effects need authority | ADRs 0002, 0005 |
| Corpus | unique numbers for each program | `corpus_numbers_are_unique` |

## Review S5c changes

| Finding | Change | Record |
| --- | --- | --- |
| QR4 | `weft_sema::on_large_stack` runs analysis, the checker and the interpreter on one thread with a 256 MiB stack; function types use `Arc`, so `Analysis` and `Checked` are `Send` and `Sync`; `weft_sema::on_current_stack` keeps them on the thread of the caller, so a test shows that 2 MiB is sufficient | `docs/architecture.md`, `limits.rs` (`the_library_has_its_own_stack`, `pipeline`), `the_current_stack_has_no_new_thread` |
| W0301 cost | W0301, W0302 and W0304 search the part of the graph that can reach the uses from the first gen node (`rules::part_of`, `rules::ranks`), with the verified propagation in the part; references into one list of places share their witnesses, and references with the same witness nodes share a search of the whole graph (`Ctx::whole`); a reference with many candidate witnesses looks for them in its region only (`Ctx::region`) | `docs/architecture.md`, `scale.rs` (`each_cause_checks_in_linear_work`, `long_lived_references_check_in_linear_work`, `nested_wildcard_places_check_quickly_on_ir_facts`, `sema_and_check_work_grow_linearly_on_ir_facts`), `agreement_random.rs` (`shared_witnesses_agree_with_spec`) |
| QR15, QR16 | types show the names of the definitions with no copy; sema borrows signatures, bodies, effects and type shapes; a struct literal finds its missing fields in the set of given ones; a `handle` looks only at its own calls, operation arguments, resumes and clause edges, and at the locals with a `sticky` capability | `scale.rs` (`many_locals_check_in_time` in a release build, `many_locals_check`) |
| QR17 | index types for functions, modules, effects and types (`weft_sema::ids`); an enum for diagnostic codes (`weft_syntax::diag::Code`); the roots of call places (`weft_sema::roots`, also `roots::TASK`) and the ids of split sides have ranges of their own; a stored value that a function value at a call is known to be has the root of that value there (`Reach::known`) | ADR 0005, corpus 143 |
| QR19 | one `local_ty`, one `multi_node` for each effect, no unused method or silenced value; `handle`, `call_value`, `perform_op` and `assign` split into parts | `docs/architecture.md` |
| QR22 | a proptest mutates corpus programs, also the modes of their functions, and checks them on a 2 MiB thread, with the agreement of the checker and the spec | `crates/weft-check/tests/mutations.rs` |
| Coverage | each module of `weft-sema` and `weft-check` has 85% or more of its lines covered (`cargo llvm-cov`) | `ids.rs` tests |

## Review round 3 changes (stage R3a)

| Finding | Change | Record |
| --- | --- | --- |
| O3-13, F3-9 | the race detector logs a read through a reference in an operand or a callee (`Machine::deref_value`); with the oracle, a display of a moved value or through a dangling reference is a fault; an abort path ends the cells of the frames that it unwinds | ADR 0010; `guards.rs` (`the_oracle_reports_what_the_stock_machine_lets_pass`, `the_oracle_accepts_reads_after_a_join_and_an_unwound_frame`) |
| I3-12 | the race detector keeps the last access of each task, path and kind, with no limit | ADR 0010; `oracle.rs` (`a_race_after_many_accesses_is_found`) |
| Q3-5 | the clock asserts of three tests become counts of work or a test that runs only in a release build | `tests.rs` (`step_facts_of_a_wide_struct_are_linear`), `props.rs` (`a_wide_recursive_type_is_fast`), `limits.rs` (`explain_folds_a_long_derivation_in_time`) |
| O3-1, O3-14 | the tail of a scope body and of a handled body moves at the tail, inside the frame; a scope or a `handle` in statement position drops its value; a `multi` handled body moves its tail in each run | ADRs 0003, 0005; corpus 150 |
| O3-2, O3-3, F3-7 | a hidden variable holds the value of a scope body, a handled body and a clause across the end of the frame; the temporaries of these frames end at their end; a temporary of a clause that `resume` gives ends at the end of the `handle`; the end of a scope that can have a child can abort | ADRs 0003, 0006; corpus 151 |
| F3-5 | a move of a part invalidates each reference that overlaps the part | `spec/weft.dl`, ADR 0003; corpus 152 |
| R3RT1 | `rest_linear(V, P)`: a move of a part that leaves a linear part does not end the value (`ends_linear`), for W0601 and W0602 | `spec/weft.dl`, ADRs 0003, 0007; corpus 153 |
| Q3-1, Q3-4 | the place fields of each full type, in a table: a second use of a generic definition with other arguments is walked; a type that cannot hold a place field is not walked; a recursive struct or enum whose cycle is on the way stops the search with a path that stands for each place field below it, also for a type that grows at each depth; each type is walked once for each set of cycles on the way; a type with more than 64 paths gets one path for each part | ADR 0007; corpus 154; `scale.rs` (`place_fields_of_a_deep_type_are_found_in_linear_work`, also cyclic, mutually recursive and growing types); `props.rs` (`place_fields_and_cycles_of_the_definitions`) |

### Review of stage R3a

| Finding | Change | Record |
| --- | --- | --- |
| place fields of a recursive type (the search did not stop on `Nest<T> { next: Option<Box<Nest<Box<T>>>> }`, gave no path below a recursion, and was exponential on a cycle) | the search of Q3-1 above; an assignment of a new value gives its place fields hidden variables, and `None` has none; a `let` or an assignment that moves a value uses its place fields (W0304) | ADR 0007; corpus 154 |
| R3RT1 shapes | a move of a field of a `linear` struct or enum leaves the shell; a clause that moves a part of a capture leaves the rest at each node that runs the clause (`Summary::rest_captures`); the drop check of a generic body (`dropped_params`, `held_params`) does not end a value at a move that leaves a rest | ADR 0007; corpus 153 |
| a task handle in a frame tail in statement position | a moved-out frame value with a task handle is dropped as `{ h }` is (W0601) | ADR 0003; corpus 150 |
| O3-13 shapes | the race detector logs the test of a literal pattern and a copy of a part in a destructure through a reference; the log drops the records of a joined task that each task that can still run sees | ADR 0010; `guards.rs`; `oracle.rs` (`the_log_forgets_a_joined_task_that_each_task_sees`) |
| diagnostic texts | the destructure hint follows the type (a tuple, a struct, or no consumer for a `Vec`); a closure that captures a local of a scope body names the local; W0602 at the end of a scope says that a task can fail; a temporary of a scope body or a clause ends at the end of that frame | `diagnose.rs` |

## Review round 3 changes (stage R3x)

| Finding | Change | Record |
| --- | --- | --- |
| F3-4 | the parameter of an `on abort` function has the type with the type parameters of the function in order (W0118) | ADR 0007; corpus 160 |
| F3-3 | an `on abort` function with a type parameter in `drops` or `holds`, or with a result that can be linear, is W0118 | ADR 0007; corpus 160 |
| F3-1 | an `on abort` function whose parameter type holds a reference cannot change its parameter (W0118): the row cannot show a change of the value apart from a change through the reference | ADR 0007; corpus 160 |
| F3-6, O3-4, I3-1 | `Task<T>` has `on abort` for W0602 only if `T` has no linear part or has `on abort` (`props.rs`); a spawn whose handle is not kept, a `fork` with linear branch values and a `join` of a linear result that can abort have rules of their own (F3-6 below) | ADR 0007; corpus 162, 401 |
| F3-8 | W0602 at a spawn or a `fork` for each linear value with no `on abort` that moves into the task: a scope can cancel the task before it runs | `spec/weft.dl`, `rules.rs`, `diagnose.rs`, `codes.rs`, ADRs 0006, 0007; corpus 161 |
| I3-2 | the unwinder finishes the cells of a closure (`ClosureVal::owned`), the captures of a task (`CodeFrame::owned`, also before the task starts), the result of a task that is done when its handle unwinds, the results of the children at the unwind of a scope or a `fork` and at a failed `fork`; a task whose handle the unwinder finished finishes its own value | ADR 0010; `abort_*` programs; `abort_paths_on_every_seed` |
| I3-3 | an unwinding defers the interrupts of its task (a cancel, a deadline, a failure of a child) until it ends; the outer unwinder finishes the value that an inner unwinding gives | ADR 0010; `interrupt_*` programs |
| I3-4 | a set of the deadlines that passed (`Machine::expired`), not one interrupt slot for each task; a deadline is not lost when the block goes into a continuation after `sim.clock.advance` | ADR 0010; `timeout_same_deadline`, `timeout_advance` |

## Review of stage R3x

| Finding | Change | Record |
| --- | --- | --- |
| block cells | a call of a closure that moved its captures takes them into cells of its frame (`take_captures`), as a task does; the unwinder finishes them also when no local holds the closure, as for the block of `with_timeout` | ADR 0010; `abort_block_cells` |
| kept handle | the unwind of a scope takes only the results of tasks whose handle was dropped, used or finished, not of a task whose live handle left the frames that unwind (`Heap::handle_dropped`) | ADR 0010; `abort_handle_kept`, `abort_handle_given` |
| deferral | an unwinding defers only the interrupts of the frames below it; a deadline of a block and a failure of a child of a scope that an `on abort` function runs hold at once (`Machine::live_base`) | ADR 0010; `interrupt_inside_on_abort` |
| F3-8 run nodes | W0602 for a task start asks that the closure of the task captures a linear variable with no `on abort`, so a block or a closure that consumes its value and then spawns into an outer scope is clean | `spec/weft.dl`, `rules.rs`, `diagnose.rs`, `codes.rs`, ADRs 0006, 0007; corpus 163 |
| generic gaps | a generic body whose task closure or fork branch takes a value of a type parameter, and one that holds a `Task<T>` across an abort, stay open until the core IR | ADRs 0006, 0007 |

## Core IR acceptance targets

The core IR replaces the fact generation of `crates/weft-sema/src/body/`. Each row is a
realistic blocker of review round 3 whose fix is in the fact generation. Its file in
`tests/ir_targets` has bad cases (`fn bad_NAME()`) that the checker accepts today and
that fault at run time, controls that the checker finds today, and clean cases that
its test blocks run. The markers give the correct result. The test `ir_targets` of
`weft-check` expects the checker to miss at least one marker in each file and to give no
error with no marker. When the checker reports each marker, that test fails, and the
file moves to `tests/programs`. At plan stage C3 the `ir` pipeline became the default,
and four targets moved (O3-5, O3-6, R3RT2, R3RT3). The markers of O3-5 got W0403 at the
fork branches that run a closure of a field that changes a captured local: ADR 0006
rejects such a branch, as it rejects `fork(|| v.push(2), ...)`. The test `ir_targets` of `weft-interp` makes sure that
each bad case faults, that each clean case runs clean with the oracle for each seed and
worker count that it tries, and that each marker is in a function that a bad case
reaches. All targets are done now, so `tests/ir_targets` has only a `README.md`.

| Rule | Finding | File | Status |
| --- | --- | --- | --- |
| A by-reference binding of a `match` whose type holds references gets the held places of the part, as a field read through a reference does, also when the binding leaves the arm or the arm changes the places after the binding (W0301, W0312; ADR 0003) | R3RT2 | `tests/programs/179_r3rt2_match_through_ref.wf` | done at plan stage C3: the `ir` pipeline (the default) enforces it; the old pipeline (`--facts=old`) does not (the `old:` markers) |
| A caller adds the places that the references behind a reference argument point into to `call_arg`, to the reads of the call node and to the reads of a task that makes the call, for a call of an item, a function value or a closure (W0312, W0405; ADR 0003) | R3RT3 | `tests/programs/180_r3rt3_held_refs_at_call.wf` | done at plan stage C3: the `ir` pipeline (the default) enforces it; the old pipeline (`--facts=old`) does not (the `old:` markers) |
| A place that a callee lends to a closure or a clause, and that the caller cannot name, gets a root of its own; a hidden variable owns it and goes out of scope right after the call, or at the end of the `handle` on the abort path; a store of it behind a reference parameter or into an `rc` object is W0204 for a closure and a clause; also through a function value, a nested higher-order call and a nested perform (W0301, W0204; ADRs 0003, 0005) | F3-2 | `tests/programs/406_references_into_callee_locals.wf` | done in the hole hunt, round 19: W0204 for a closure of a body that a callee runs with its own local; the core IR has the rest |
| A callee, a closure or a clause that stores a reference to a place of a parameter into the same parameter: the caller has the reference after the call, also when the callee changes the place after the store (W0301); a callee that changes a place and then reads the references that the caller has in the same argument is W0312 at the call | hole hunt, round 19 | `tests/programs/407_callee_stores_own_reference.wf`, `crates/weft-cli/tests/self_references.rs` | done: the summary parts `stale` and `self_read` |
| A part of a local that gets the result of a call with the old part as its argument, when the callee waits at a `multi` operation: a change of the referent makes the copy of the frame invalid (W0301) | hole hunt, round 20 | `tests/programs/440_parts_across_resumes.wf`, `crates/weft-cli/tests/parts_across_resumes.rs` | done: `handlers::copy_node` |
| A call that runs the clauses of two handlers, or a clause that performs again: a value that an earlier run takes is gone for a later run (W0302, W0502) | hole hunt, round 20 | `tests/programs/441_two_handlers_at_a_call.wf`, `crates/weft-cli/tests/two_handlers.rs`, `crates/weft-cli/tests/repeated_operations.rs` | done: `Summary::perform_after`, `factgen::perform_sites`, `Frames::twice_of` |
| A clause that stores a reference into a part of a local (`h.r = &u[0]`), when other code of the same call changes the referent after the store: a read after the call, or by code of the call that runs later, is W0301 | hole hunt, round 20 | `tests/programs/441_two_handlers_at_a_call.wf`, `crates/weft-cli/tests/two_handlers.rs` | done: `handlers::clause_stale`, `handlers::use_lost_reads` |
| A failure that leaves a clause, a handled body or a scope body in the middle: a reference that the code changed the referent of is W0301 on that path, and a value that it moved is W0302 | hole hunt, round 21 | `tests/programs/450_failure_leaves_a_clause.wf`, `crates/weft-cli/tests/failure_paths.rs` | done: `handlers::clause_stale`, `handlers::abort_nodes_of`, `HandleOut::unwind`, `Frames::clause_aborts` |
| A result whose references all have a stated place holds only these places; the references in the items are behind it. So the time of the checker does not grow with each parallel chain over items that hold references | hole hunt, round 22 | `tests/programs/451_results_with_stated_places.wf`, `crates/weft-cli/tests/stated_results.rs` | done: `sig::ret_of`, `sig::has_unstated_part` |
| A task that starts in a clause of a handler, or in a function that the clause calls, can run while the function waits at an operation of a caller: the summary has its places (`waits`). The operations that a task of a clause or of a closure performs are in the summary too (`task_effects`, W0314) | hole hunt, round 23 | `tests/programs/452_tasks_in_clauses.wf`, `crates/weft-cli/tests/clause_tasks.rs` | done: `tasks::waits_of`, `factgen::emit_clause`, `summarize::closure` |
| A generic function that gives a value of a type parameter to a task keeps the task on its worker. If it gives the value to a `fork` branch, a closure in the type argument that holds an `Rc` is W0401 at the call | hole hunt, round 24 | `tests/programs/453_generic_tasks.wf`, `crates/weft-cli/tests/generic_tasks.rs` | done: `generic::finish`, `templates::call` |
| A call that moves into a closure, a clause, a callee, a list or a scope keeps each fault: the summaries and the facts of the code around it have the clauses, the changes after a run (W0312), the `once` closures behind references (W0302) and the function values in captures | hole hunt, round 25 | `tests/programs/454_moved_calls.wf`, `crates/weft-cli/tests/moved_calls.rs` | done: `templates::rest_copies`, `handlers::copy_node`, `transfer::made_fns`, `transfer::once_moves`, `Tc::fn_joins`, `handlers::clause_perform_run_at` |
| A function value that a node runs again, late, before a failure or from more than one frame keeps each fault: the summaries have the tasks that a closure starts in a scope of its maker, the changes before a failure and the parts of a local that end (W0405, W0502, W0301, W0312) | hole hunt, round 26 | `tests/programs/455_repeated_values.wf`, `tests/programs/456_multi_runs.wf`, `tests/programs/457_inner_closure_tasks.wf`, `crates/weft-cli/tests/moved_calls.rs` | done: `Apps::settle`, `Summary::task_uses`, `templates::changes_before_abort`, `factgen::lost_runs` |
| A callback that a task or a clause runs between two runs of another callback: a reference that the other callback keeps is invalid at its next run if the first one changes the place (W0301). A clause that gives a closure to a callee runs the clauses of the handlers around it (W0301) | hole hunt, round 26 | `tests/programs/458_callbacks_by_turns.wf`, `tests/programs/459_clause_outer_handler.wf`, `crates/weft-cli/tests/callback_turns.rs` | done: `Run::turns`, `tasks::turns`, `handlers::clause_turns`, `clause::runs_inside` |
| A result of a type that holds a reference and does not show it (`enum E { A(&u64) }`) points into the arguments of the call (W0301) | hole hunt, round 27 | `tests/programs/460_hidden_references.wf` | done: `sig::count_refs` |
| The order in which a callee runs two callbacks comes through recursive functions and through more calls (W0301) | hole hunt, round 27 | `tests/programs/461_turns_of_callees.wf`, `callback_turns.rs` | done: `sig::join_run`, `tasks::turns` |
| A callback keeps a reference into a local of a closure of the callee, and another callback reads it after the end of the local (W0312). A callee runs a callback that keeps a reference and then, in a task, one that changes the place (W0301) | hole hunt, round 28 | `tests/programs/462_closure_local_given.wf`, `tests/programs/463_kept_then_changed.wf`, `callback_refs.rs` | done: `factgen::owned_locals`, `Applied::behind` |
| A body in a closure, a handler, a clause or a scope has the errors of the body in a function: a callee keeps a reference across an operation, or holds a result while the value runs again (W0312), a closure leaves with a reference into a local (W0204), code of a caller runs a closure on two tasks (W0405) | hole hunt, round 29 | `tests/programs/464_moved_bodies.wf`, `moved_bodies.rs` | done: `Handlers::inner_ops`, `factgen::kept_escapes`, `Handlers::inner_run_at`, `Run::held_by_arg` |
| A closure that a function gives back has the errors of its body at the node that runs it: a held result, a kept reference, a task or a place three references deep in conflict with a captured callback (W0312, W0301), and a `once` closure that it holds two times (W0502) | hole hunt, round 30 | `tests/programs/465_made_bodies.wf`, `made_bodies.rs` | done: `transfer::held_of`, `Apps::add_kept`, `templates::during_check`, `apply::held_closure`, `dups::copied_twice`, `RunOrder::keeps` |
| What a callback gives back is a place of the caller: a body that changes, reads, holds or runs it, also in a task or through a second callback, has the errors of the same code on the place (W0301, W0312, W0405). Code of a caller that gets two callbacks can run them in each order (W0301). A type that has itself as a part next to a reference holds more than one reference (W0312) | hole hunt, round 31 | `tests/programs/466_callback_results.wf`, `callback_results.rs` | done: `gret::held_over`, `HeldResult::threads`, `gret::changed_keys`, `transfer::note_turns`, `apply::many_refs` |
| A closure that a function gives back changes a place through a captured reference or through the result of a captured callback, and uses another captured reference after it: the maker or the run has the W0312 or W0301 of the same code in a function | hole hunt, round 32 | `tests/programs/467_captured_references.wf`, `reference_holders.rs` | done: `summarize::made_effects`, `gret::held_over` |
| A function uses the place that a callback gives back: it stores a value there, or runs a function value from there, also through a list, a closure, a task or a type parameter. The caller sees the store and the run (W0301). References and function values deep in an argument, also by value, have the errors of the same code on the place (W0301, W0312) | hole hunt, round 35 | `tests/programs/468_places_of_results.wf`, `callback_stores.rs`, `nested_arguments.rs` | done: `IRoot::Result`, `apply::result_puts`, `apply::refs_behind`, `transfer::results_in` |
| A function gives a callback to code of the caller that is a callback too. The code uses, changes, stores into or passes on what the callback gives back. The caller has the errors of the same code with no callback (W0301, W0312, W0405), also through closures, tasks, clauses and more functions | hole hunt, round 38 | `tests/programs/469_callbacks_of_callbacks.wf`, `given_callbacks.rs` | done: `transfer::via_gives`, `via_from`, `via_ret`, `put_param`, `iface_body` |
| A change of the place that a callback gives back does not change the places behind the references in it, and a change behind them does (W0301) | hole hunt, round 30 | `tests/programs/493_behind_a_callback_result.wf`, `crates/weft-cli/tests/callback_results.rs` |
| A closure performs an operation that gives a reference back. The clause can give a variable that the closure names too: a change of the variable ends the reference (W0301), also through a captured reference, another operation, a callback, a clause or a scope | hole hunt, round 39 | `tests/programs/480_results_of_operations.wf`, `operation_results.rs` | done: `clause::captured_back` |
| A reference goes through more than one operation, or through an operation and a function value: a clause can store what a callee gets from another value or clause, and a change of the variable ends the reference (W0301) | hole hunt, round 40 | `tests/programs/481_operation_chains.wf`, `operation_chains.rs` | done: `clause::captured_call_back`, `clause::given_again`, `clause::handed_out`, `clause::resumed_locals`, `templates::fn_stores` |
| A clause that stores a reference to its own local, or a closure over it, behind a parameter of the function is W0204 | hole hunt, round 41 | `tests/programs/482_clause_stores_its_local.wf`, `escaping_locals.rs` | done: `handlers::map_stored` |
| The check of paths below a place of another capture ends | hole hunt, round 41 | `scale.rs` (`stores_through_two_captures_check_quickly`) | done: `Roots::fits`, `Roots::handle_place` |
| The handled code does not use a local of a clause that ended, changed or moved away before the `resume` (W0301) | hole hunt, round 42 | `tests/programs/483_clause_locals_in_use.wf`, `clause_leftovers.rs` | done: `handlers::own_rows`, `SlotHolds::ended` |
| A later run of a clause does not change a local that the first run still uses (W0301) | hole hunt, round 42 | `tests/programs/483_clause_locals_in_use.wf`, `clause_leftovers.rs` | done: `handlers::continuations` |
| A stored closure that runs another closure of the clause has the changes of that closure | hole hunt, round 42 | `tests/programs/483_clause_locals_in_use.wf`, `clause_leftovers.rs` | done: `clause::Waiting` |
| A later run of a clause does not race with a task on a variable of the first run (W0405) | hole hunt, round 42 | `tests/programs/484_clause_variables_later.wf`, `clause_leftovers.rs` | done: `Waiting::shared`, `handlers::own_rows` |
| A new value that a stored closure gives a variable of a clause is there for each later read | hole hunt, round 42 | `tests/programs/484_clause_variables_later.wf` | done: `clause::Waiting` |
| A clause that stops leaves no reference to its local in a part of a variable (W0301) | hole hunt, round 43 | `tests/programs/485_stopped_code.wf`, `stopped_code.rs` | done: `handlers::with_cleanup` |
| A failed task stops the code of its scope where the code waits, and the code after the `Fail` handler sees the state there (W0301) | hole hunt, round 43 | `tests/programs/485_stopped_code.wf`, `stopped_code.rs` | done: `frames::open_scopes` |
| The clause of `Fail` for a failed task runs after the scope unwinds, so it reads no local of the scope body (W0301) | hole hunt, round 46 | `tests/programs/486_clause_of_a_failed_task.wf`, `stopped_code.rs` | done: `Handlers::stop_uses` |
| The same if the scope is in a callee, or a time limit of a callee ends (W0301) | hole hunt, round 47 | `tests/programs/487_failure_in_a_callee.wf`, `stopped_code.rs` | done: `frames::fails_inside` |
| The locals of the branches of a `fork` end before the clause of `Fail` for a branch that fails (W0301) | hole hunt, round 48 | `tests/programs/488_failed_branch.wf`, `stopped_code.rs` | done: `FrameEnd` on the abort path of a `fork` |
| A closure that a clause stores captures a local of another closure of the clause: a run of it reads what the local points into (W0405) | hole hunt, round 52 | `tests/programs/489_closure_in_a_clause.wf`, `clause_leftovers.rs` | done: `clause::frame_clause` |
| The code of a handler in a clause of another handler stops: the ends of its locals and its changes reach the site of the outer handler (W0301) | hole hunt, round 53 | `tests/programs/490_stopped_handler_in_a_clause.wf`, `stopped_code.rs` | done: `handlers::clause_stale` |
| A clause stops past its handler, and the code after that handler has a new value for the variable: the path of the abort has the end of the locals of the clause and its changes after a `resume` (W0301) | hole hunt, round 54 | `tests/programs/492_new_value_after_a_stopped_clause.wf`, `stopped_code.rs` | done: `handlers::abort_changes` |
| An extern function reads what a callback gives back, gives it to another callback, and changes it if the row has `mut(f)` (W0301, W0405) | hole hunt, round 56 | `tests/programs/491_extern_callbacks.wf`, `extern_functions.rs` | done: `sig::foreign_fn_parts` |
| A clause waits at its `resume` and the handled code stops: the path of the abort has the end of the locals of the clause, and the changes that the clause made after a store (W0301) | hole hunt, round 57 | `tests/programs/494_parts_and_waiting_clauses.wf`, `stopped_code.rs` | done: `handlers::abort_changes`, `handlers::clause_stale` |
| A closure gives a captured variable a new value and then stores a reference or a function value into a part of it (W0405, W0301) | hole hunt, round 57 | `tests/programs/494_parts_and_waiting_clauses.wf`, `closure_parts.rs` | done: `Summary::late_parts` |
| A function value that a callee runs performs effects of the caller: their order and their number are not known (W0301) | hole hunt, round 59 | `tests/programs/495_operations_of_a_callback.wf`, `callback_operations.rs` |
| A generic closure holds the places of its own arguments only, and a check of a generic enum that has larger types of itself ends | review of PR 450 | `tests/programs/495_operations_of_a_callback.wf` |
| The result of `with_timeout` holds the references and the function values that the block gives back (W0301, W0405) | hole hunt, round 60 | `tests/programs/496_results_of_a_timeout.wf`, `timeout_results.rs` |
| Two closures of one maker are two values, and a callee that runs the result of a value of a parameter changes what that value got (W0301, W0405) | hole hunt, round 61 | `tests/programs/497_two_closures_of_a_maker.wf`, `made_pairs.rs` |
| A copy of a reference that a captured or given value holds, after a change of the place that it points into, is a use of the reference (W0312) | hole hunt, round 62 | `tests/programs/498_copies_of_old_references.wf`, `kept_copies.rs` |
| A closure that the body of a `scope` or a `handle` makes keeps the last value of a variable of the block around that body (W0405, W0301) | hole hunt, round 67 | `tests/programs/499_closures_of_inner_bodies.wf`, `inner_makers.rs` |
| A run of a closure uses the values that its captured variables have now, also if another closure made it, and runs the functions behind the references that it owns (W0301, W0405) | hole hunt, round 69 | `tests/programs/500_current_values_of_captures.wf`, `current_values.rs` |
| A closure that another closure wraps or makes has the same effects through a call: the references that it gives back, the reads of the tasks that it starts, and its reads as a task of a clause (W0312, W0405) | hole hunt, round 71 | `tests/programs/501_closures_through_calls.wf`, `closures_through_calls.rs` |
| A closure that calls a closure whose operation can resume more than once runs its rest again: no `once` value lives across the call (W0503) | hole hunt, round 72 | `tests/programs/502_multi_through_closures.wf`, `multi_through_closures.rs` |
| A closure runs its rest again if it calls a closure from outside whose operation can resume more than once: a reference in the rest must live after the changes of the rest (W0301, W0302) | hole hunt, round 73 | `tests/programs/503_rest_of_a_closure_again.wf`, `closures_run_again.rs` |
| Code that a callee runs, and that changes or reads a place of its caller through the result of an operation, meets the references and the tasks of the callee (W0301, W0312, W0405) | hole hunt, round 82 | `tests/programs/504_changes_through_results.wf`, `changes_through_results.rs` |
| A callback that starts a task on a scope of its maker gives the places of the callee to the task: the callee and the maker must not change them later (W0405) | hole hunt, round 83 | `tests/programs/505_spawned_by_callbacks.wf`, `spawned_by_callbacks.rs` |
| A generic function that forks with a value of a type parameter (W0401), moves it (W0604), or holds it while an operation or a callback fails or resumes two times (W0602, W0503) gives the error to the call or the item value that has the type argument | hole hunt, rounds 84 (issue #54) and 85 | `tests/programs/506_type_argument_kinds.wf`, `507_held_over_callbacks.wf`, `508_copies_through_generics.wf`, `509_aborts_in_callees.wf`, `type_argument_kinds.rs` |
| A generic function that holds a result of a callback while it gives another result to a callback, gives the result to a second function, or takes a result out of a list: the call gets the error if the code frees what the result reads (W0312) | hole hunt, round 86 | `tests/programs/510_results_that_free_results.wf`, `two_callback_results.rs` |
| A closure that keeps a reference stays in a struct, an enum, a list or another holder that a callee gets: the call gets the error if code of the callee, of a callback, of a clause or of a task frees the place of the reference (W0312) | hole hunt, round 87 | `tests/programs/511_closures_in_holders.wf`, `held_closures.rs` |
| A use of a reference to a struct, an enum or a list can run a closure in it: what the closure keeps must live (W0301); a generic function that uses a reference to a result of a callback after another callback gives the error to the call (W0312) | hole hunt, round 88 | `tests/programs/512_references_to_holders.wf`, `referenced_holders.rs` |
| A closure of a closure that an inner `handle`, `scope` or clause makes performs through the handler of an outer `handle` while that handler runs (no W0708), and W0313 rejects it if it runs after the handler | track P | `tests/programs/532_closures_of_closures_in_handlers.wf`, `nested_handler_closures.rs` |
| A spawn whose handle is not kept drops `T` (W0601 at the spawn, or where a plain linear value in the same position gets it: an `if`, a block, a loop body, a closure call, the body of the scope; W0602 at the scope for a linear `T` with no `on abort`; `T` in `drops` in a generic body); a `fork` that can abort needs `on abort` for each linear type of a branch value (W0602 at the `fork`); a `join` that can abort needs `on abort` for a linear `T` (W0602 at the `join`) (ADRs 0006, 0007) | F3-6 (O3-4, I3-1) | `tests/programs/401_task_results_that_end.wf` | done in the hole hunt, round 19: W0602 at the `fork`, the `join` and the scope (issue #73); the core IR has the rest |
| A run of a function value that can be a closure stored in a place (a field, an element or a part, also behind a reference, in a `Box`, or in a value that a callee returns) writes and reads what each closure stored there writes and reads; a task or a fork branch has this footprint, also when its callee reads the closure from a container behind a reference parameter (W0405, W0301; ADRs 0005, 0006) | O3-5 | `tests/programs/177_o3_5_field_closure_tasks.wf` | done at plan stage C3: the `ir` pipeline (the default) enforces it; the old pipeline (`--facts=old`) does not (the `old:` markers) |
| A place through an `Rc` handle also reads the handle place, also in the reads of a task, so a move, a new value or the end of the scope of the handle (also in a loop body), or a move or a new value of the field or the value that holds it, conflicts with the task (W0405; ADR 0003) | O3-6 | `tests/programs/178_o3_6_rc_handle_tasks.wf` | done at plan stage C3: the `ir` pipeline (the default) enforces it; the old pipeline (`--facts=old`) does not (the `old:` markers) |

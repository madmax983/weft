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
verification results:: 199 verified, 0 errors
```

The count is from track P "W0405 against the task model" (2026-12-04), with the
module `task_conflict`. The per-module counts of `tasks` (plan stage R0z Z9c-A) and
`window` (Z9c-B) are not recorded.

| Module | Verified |
| --- | --- |
| `places` | 27 |
| `dataflow` | 16 |
| `modes` | 9 |
| `lifecycle` | 15 |
| `tasks` | not recorded (see below) |
| `window` | not recorded (see below) |
| `task_conflict` | 12 (track P, W0405 against the task model) |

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
The checker decides W0406 (`not_uniq`) and W0403 with `submode` on the axis of
uniqueness, and W0401 and `pinned` with `join` and `submode` against
`CROSSES_THREADS`. Sema joins the uniqueness of two values, of the states of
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

| Exec function | Ensures |
| --- | --- |
| `Continuation::new` | The state is `Fresh`. |
| `Continuation::resume` | The resume succeeds only if the state is `Fresh`, or `Resumed` for a `multi` continuation. A second resume of a `once` continuation fails with `AlreadyResumed`. A resume after a drop fails with `AlreadyDropped`. A failure does not change the state. |
| `Continuation::drop_now` | The drop aborts only a `Fresh` continuation. Otherwise it does not change the state. The mode does not change. |
| `Linear::new` | The state is `Live`. The record keeps the `on abort` flag of the type. |
| `Linear::consume` | The consume succeeds only for a `Live` value. A failure (`NotLive`) does not change the record. |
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

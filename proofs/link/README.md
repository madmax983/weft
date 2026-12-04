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
./verify.sh            # runs ./check-copies.sh first, then Verus
```

The results must be:

```text
check-copies: 17 included source files, no shadow copies, 0 verbatim copies identical
verification results:: 379 verified, 0 errors
```

The count is from track P (2026-12-04, `footprint_link`), with the modules
`tasks`, `window`, `factgen`, `ir_wf`, `ir_cells`, `ir_temps` and `ir_embed`. The per-module counts of `tasks` and `window` are not
recorded.

| Module | Verified | What it is |
| --- | --- | --- |
| `places`, `dataflow`, `lifecycle` | 29, 16, 15 | Included from `crates/weft-verified/src/` |
| `tasks` | not recorded | Included from `crates/weft-verified/src/` (plan stage R0z Z9c-A, P1) |
| `window` | not recorded | Included from `crates/weft-verified/src/` (plan stage R0z Z9c-B, P2) |
| `factgen` | in the total | Included from `crates/weft-verified/src/` (track P stage P2: the reference-fragment rules of the fact templates) |
| `ir_wf` | in the total | Included from `crates/weft-verified/src/` (track P stage P3 part 1: the IR edge rules V1, V2, V3, V7; `weft_ir::verify` calls them) |
| `ir_cells` | in the total | Included from `crates/weft-verified/src/` (track P stage P3 part 2: the IR cell rules V4, V5, V6 on bit sets, and V4 on each path from the entry; `weft_ir::verify` calls them) |
| `ir_temps` | in the total | Included from `crates/weft-verified/src/` (track P stage P3 part 3: the IR rule V12, one `Live` of each temporary and the order of the frame end; `weft_ir::verify` calls it) |
| `ir_embed` | in the total | Included from `crates/weft-verified/src/` (track P stage P4 part 1: the embedding check of the reference facts of a body; no caller yet) |
| `model`, `soundness`, `cfg` | 2, 24, 7 | Included from `proofs/borrowing/src/` (base model and B1) |
| `layout`, `layout_proof`, `layout_examples` | 5, 34, 25 | Included from `proofs/borrowing/src/` (B3) |
| `effects_model` | 0 (specs only) | Included from `proofs/effects/src/model.rs` |
| `places_link` | 29 | L1: rule 3 and the B3 model |
| `footprint_link` | 18 | L1b: footprints, `within` and `overlaps` |
| `dataflow_link` | 20 | L2: `propagate` and the B1 CFG checker |
| `embed_link` | in the total | L2-IR: the B1 CFG of a mirror that passes `embed_errors`; the hypotheses of L2 as lemmas |
| `lifecycle_link` | 8 | L3: the lifecycle state machines and the effects machine |
| `examples` | 23 | Vacuity guards and gap witnesses |

The proofs do not use `assume`, `admit`, `external_body`, or new axioms.

### CI

`../verify-all.sh` runs this crate, and the CI job runs `../verify-all.sh`.
`verify.sh` runs `check-copies.sh` first.

## How the crate uses the sources

The crate does not copy definitions. `src/lib.rs` includes the source files
with `#[path]`. Thus each theorem is about the code that the checker runs,
and about the model definitions that the soundness proofs use. Verus
verifies the included files again in this crate.

A copy can drift from its source. An include cannot. If a change to an
included file breaks a link theorem, `verify.sh` fails.

`check-copies.sh` makes sure of these things:

1. `src/lib.rs` includes exactly the files in the list `EXPECTED` of the
   script. Each include has the form `#[path = "..."]` on a line of its own.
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

The exec core has `within`, `overlaps`, `overlaps_wild` and `inside_stated`.
The checker uses them for the signature cover (W0703, W0312), the overlap of
arguments (W0405), the stated places of a result (W0203, W0204) and the task
rules (W0605). `Ctx::overlaps` and `Ctx::inside_stated` in
`crates/weft-check/src/rules.rs` call `overlaps_wild` and `inside_stated`.
They compare only the roots themselves. L1b gives these functions a meaning
in the B3 model.

### The footprint

A concrete location is a root and a concrete path: model steps, each with an
index. The index selects one kid of a `Kid` step.

| Definition | Meaning |
| --- | --- |
| `lfoot(lp, r, c)` | The B3 footprint of the model place `lp`: `r` is the root of `lp`, and the flat path of `lp` is a prefix of the steps of `c`. |
| `side_ok(cut, s, i)` | If `s` is a split side `[..k]` or `[k..]`, the index `i` is below the split point `cut(k)`, or at or above it. Else true. |
| `foot(cut, root, p, r, c)` | The footprint of the exec place `(root, p)`: `lfoot` of the coarse model place `lplace(root, coarse(p))`, and `side_ok` at each position of `p`. |

`lemma_lfoot_parts` proves that `lfoot` is the B3 footprint of a mutable
argument: a location is in `lfoot(lp)` exactly when its structured place is
in the inline part of `lp` (the same hops, a longer tail) or in a kid that
`lp` owns (more hops, and the first new hop goes through the tail of `lp`
and more: `owned_under`). These are the parts that `lcallee_effect` lets a
callee change (`in_mut_region`, `kid_mut`, `full_fp`).

The split points `cut` are free. Each theorem holds for all split points.

### Theorems

| Theorem | Statement |
| --- | --- |
| `thm_overlaps_sound` | For all places and all split points: if the footprints of `(ra, a)` and `(rb, b)` have a common location, then `ra == rb` and `spec_overlaps(a, b)`. The split rows: two sides of one split have disjoint footprints, so `overlaps` can say false for them. `Elem` and each side, and sides of different splits, can share a location. |
| `thm_within_footprint` | For all places and all split points: if `spec_within(m, d)` and `same_stab(m, d)` (the same stability at each position of `d`), then the footprint of `m` is inside the footprint of `d`. A split side is inside `Elem`, and inside the same side of the same split. |
| `lemma_typed_same_stab`, `thm_within_footprint_typed` | Typed coarse places (`typed_by`) have `same_stab`. Thus inclusion soundness holds for typed places with no extra hypothesis. |
| `lemma_prefix_within` | A place is within each of its prefixes, with the same stability. Thus the footprint of a place is inside the footprint of its wildcard base. |
| `thm_overlaps_wild_sound` | `spec_overlaps_wild`: inside one one-place wildcard place, a common location of the footprints of the places gives it. Else a common location of the footprints of the outermost bases gives it. If the bases are prefixes of the places, a common location of the footprints of the places also gives it. |
| `thm_inside_stated_sound` | If `spec_inside_stated(a, d, wild, base)`: for a wildcard place, the base exists, and the footprint of `a` is inside the footprint of the base. Else the footprint of `a` is inside the footprint of `d`, and a mutation of `d` does not kill a reference into `a` (not by rule 3, not by `lkills` on the embedded places, and not by `lkills` on the coarse places). |
| `within_in_model`, `overlaps_in_model`, `overlaps_wild_in_model`, `inside_stated_in_model` | The exec tests of the checker (the root test, then the verified function). The proofs use only the postconditions of `within`, `overlaps`, `overlaps_wild` and `inside_stated`. |

| Example | What it shows |
| --- | --- |
| `ex_footprint_not_vacuous` | Vacuity guard: with the split point 2, kid 1 is in the footprints of `v.f[..k]` and `v.f[]`. Kid 2 is in the footprint of `v.f[k..]` and not in that of `v.f[..k]`. |
| `ex_within_needs_same_stab` | Gap witness: `spec_within` does not compare the stability. A stable field is within an unstable field with the same id, but the footprints are disjoint. |

### Limits

* Only the soundness directions. The link does not prove that `overlaps`
  is false for disjoint footprints, or that `within` is true when one
  footprint is inside another. `overlaps` is true for steps that the model
  makes disjoint (for example the same field id with a different stability).
* `thm_within_footprint` needs `same_stab`. Sema gives it for typed places
  (`lemma_typed_same_stab`). The link does not prove that sema makes typed
  places (see "Stability that does not come from the type" below).
* The wildcard footprint is the footprint of the outermost base. The link
  does not prove that the facts give the outermost base (`outer` in
  `rules.rs`, `wild_base` in `weft-facts`), or that a base is a prefix of its
  place. The third row of `thm_overlaps_wild_sound` states the prefix as a
  hypothesis.
* The roots: `Ctx::overlaps` compares the roots of the pair that it gives to
  `overlaps_wild` (the places, or the outermost bases). The link function
  takes the roots of that pair. The link does not prove that a base has the
  root of its place. `Ctx::inside_stated` compares the root of `a` with the
  root of the base (or of `d`). The link does not prove that the base is the
  parent of `d` without the last step.
* The diagnostics that use `within` (`diagnose.rs`) and the oracle
  (`weft-interp`) call `within` directly. Only `within_in_model` covers them.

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
rejects more. The link does not prove this step.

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
  acceptance condition: a returned reference comes from an argument that the
  call does not kill. No rule in `spec/weft.dl` states it. W0312 does not give
  it: the `in` form of ADR 0005 lets a mutated argument and the argument of the
  result overlap. For example, `pick(w: &World, e: &Entity in w.entities[]) ->
  &Entity in w.entities[] / mut(w.entities)` called as `pick(&w, x)` with
  `x = &w.entities[0]` is accepted. The call mutates `w.entities` and returns
  a reference that comes from `x`, so in B1 terms it kills the group of `x`,
  and `ret_ok` is false. Rule 3 in the body of `pick` makes this program safe,
  but `thm_w0301_no_ub` does not apply to it.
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

## L2-IR. The embedding of the reference facts (`src/embed_link.rs`)

Track P stage P4 part 1 (`docs/plan/p4-l2ir.md`, `docs/ir.md` 9.1).
`ir_embed::embed_errors` checks a mirror of the reference fragment of a
body: one instruction for each fact node (`Borrow`, `Child`, `Copy`,
`Read`, `Write`, the `Main` node of a `Call`, `Nop`), the successors, the
group of each variable, and the facts of the checker at each node
(`rebound_at`, `uses`, `invalidated_at`). If its result is empty, the facts
are the facts of the instructions (the checker can only have more uses and
invalidations, and fewer kills), and `unb` exists.

`embed` maps the mirror to a B1 CFG with the two-node call of `ir §9.1`: a
`Call` has no result, and the `Ret` node of the IR call is a `Copy` or a
`Child` of its own. `Nop` is a call with no arguments.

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
| `thm_ir_w0301_no_ub` | If the check passes and the checker accepts the facts of the mirror, no run of `embed(b)` has UB. |

The glue (track P stage P4 part 2) is `weft_sema::factgen::embed::mirror`.
It builds the mirror of a component from the IR statement of each node that
binds a reference (`dst = &x`, `dst = &(*s)[i]`, `dst = &(*s).f[i]`,
`dst = copy s`, and a reference parameter at the entry) and from the facts.
`crates/weft-check/tests/embed.rs` runs it on each component of the corpus
and runs `embed_errors` on each mirror: 1023 of 2852 components are in the
fragment (253 with references), and each one passes. On each mirror with
references, the test also adds a false end and drops a use: the check
finds each change. With part 3 (parameters and the end of a version), 1057
of 2880 components are in the fragment.

## L3. Lifecycle (`src/lifecycle_link.rs`)

The interpreter keeps one exec record per continuation (`Continuation`) and
per linear value (`Linear`). The effects model keeps a `Kont` record per
continuation and a `Res` record per linear resource.

### The relations

`kont_rel` requires the same mode (`multi`) in each state:

| Exec state | Model record (`kont_rel`) |
| --- | --- |
| `Fresh` | `used == false` |
| `Resumed` | `used == !multi` (the model never marks a `multi` record used) |
| `Dropped` | `multi || used` |

`lin_rel` maps `Live`, `Consumed` and `Aborted` to the same model states, and
requires the same `on abort` flag.

### Theorems

Each function calls one exec operation. Its proof uses only the postcondition
of that operation. Each model step is the model function itself.

| Function | Exec operation | Statement |
| --- | --- | --- |
| `perform_linked` | `Continuation::new` | `do_perform` adds a model record. The new exec record and that record satisfy `kont_rel`. |
| `resume_linked` | `resume` | A success is the model step `step_resume`, and the records stay related. If the model state is `err_resume_used`, the exec resume fails and does not change the record. Before a drop, the exec succeeds exactly when the model allows the resume. After a drop, the exec resume fails. |
| `return_linked` | `drop_now` at a clause return | The step is `step_return`, and the records stay related. For a `once` continuation, the exec aborts exactly when the model sends the captured frames to the unwinder. |
| `end_linked` | `end` after a drop | The model record does not change. The exec record is `Dropped`, and the records stay related. |
| `unwind_drop_linked` | `drop_now` in the unwinder | If the model drops (`holds_fresh`), the exec aborts and the step is `step_unwind_drop`. Else the records stay related. |
| `acquire_linked` | `Linear::new` | `do_acquire` adds a model resource. The new exec record and that resource satisfy `lin_rel`. The interpreter gives the `on abort` flag of the type. |
| `consume_linked` | `consume` | A success is the model step `step_consume`. If the model state is `err_consumed_twice`, the exec consume fails and does not change the record. |
| `unwind_linked` | `unwind` | The exec runs `on abort` exactly when the model resource is live and has `on abort`. Then the step is `step_unwind_abort`. For a live value with no `on abort`, the exec unwind fails, and the model state is `err_no_on_abort`. For a value that is not live, the exec does not run `on abort`, and the model state is `err_unwind_dead`. |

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

* `drop_now` on a fresh `multi` continuation reports an abort. The model does
  not unwind a `multi` continuation (`holds_fresh` is false), and its record
  does not change (`ex_multi_drop`). E5 says that such a continuation holds
  no linear value and no fresh `once` continuation. Thus the unwind of the
  interpreter has nothing to finalize. The link does not prove this
  consequence.
* After that abort, the exec record is `Dropped`, and an exec resume fails.
  The model record does not change, and the model allows the resume
  (`ex_multi_dropped_resume`). The interpreter does not get to this state
  for a copy of a frame. A copy of a `multi` continuation gives each
  `Clause` frame in it a copy of its continuation record, with copies of its
  frames (`crates/weft-interp/src/machine/effects.rs`, `copy_frames`). So one
  copy can return without a resume, and another copy can then resume its own
  record (`crates/weft-interp/tests/programs/multi_nested_drop.wf`). The
  exec resume still fails for the one record that the abort dropped.
* When the clause of a continuation ends (a return, an unwind, or a drop of
  frames that do not run), the interpreter ends the exec record with `end`
  (`end_linked`). The record is then `Dropped`, and an exec resume fails. The
  model has no step there: the model record does not change, and for a
  `multi` record the model allows a resume. The checker keeps a closure that
  resumes inside its clause (W0313, W0314), so a checked program does not
  resume an ended record. The exec fault catches the rest.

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
| `ex_embed_ok_not_vacuous` | Vacuity guard for L2-IR: a mirror with one `Nop` passes `spec_embed_ok` and `spec_bound_ok`; a mirror whose checker facts miss the use of a `Read` does not. |
| `ex_double_resume` | A second exec resume of a `once` continuation fails where the model state is `err_resume_used`. |
| `ex_once_drop`, `ex_multi_drop` | The abort at a clause return, for `once` and for `multi`. |
| `ex_multi_dropped_resume` | Gap witness: an exec resume after the `multi` abort fails, and the model allows it. |
| `ex_consume_twice` | Vacuity guard for `Linear`: acquire and consume are the model steps. A consume from a duplicated frame fails where the model state is `err_consumed_twice`. |
| `ex_unwind_once` | The unwinder runs `on abort` once (`step_unwind_abort`). A duplicated pending frame then finds a dead value (`err_unwind_dead`), and the exec unwind does not run `on abort` again. |
| `ex_unwind_no_on_abort` | Vacuity guard for E3: the unwinder finds a live value with no `on abort` (`err_no_on_abort`). The exec unwind fails and does not change the record. |

## Mutation tests

`mutations/run.sh` runs the mutation tests. Each mutation changes a copy of
the sources in a temporary directory. The test passes if `verify.sh` fails on
the copy. The script does not change the repository. The script needs
`python3` and `verus`. It takes about ten minutes. All 42 mutations make
`verify.sh` fail. For 21 of them, `crates/weft-verified` still verifies
alone.

```bash
mutations/run.sh          # all mutations
mutations/run.sh m3b l2   # some mutations
```

The column "Core verifies" says if `crates/weft-verified` still verifies
alone on the copy. If it does, only the proofs in `proofs/` find the change.
For d1 and d2, only the lemma in `dataflow.rs` fails. The link uses the
postcondition of `lemma_step_sound`, and a failed lemma body does not change
that postcondition.

| Mutation | What it changes | Core verifies | Fails in |
| --- | --- | --- | --- |
| m1 | Rule 3 without the unstable step (spec and exec). | no | `weft-verified places.rs`, `places_link.rs` |
| m1b | As m1, and the lemmas of `places.rs` that need the unstable step change too. | yes | `places_link.rs` |
| m2 | Rule 3 needs two steps after `m` (spec and exec). | no | `weft-verified places.rs`, `examples.rs`, `places_link.rs` |
| m11 | Rule 3 needs the unstable step after the first step past `m` (spec and exec). | yes | `examples.rs`, `places_link.rs` |
| m3 | `Elem` and `Seg` do not alias (spec and exec). | no | `weft-verified places.rs`, `places_link.rs` |
| m3b | As m3, and `Seg` is not within `Elem` (spec and exec). | yes | `places_link.rs` |
| m4 | `Deref` does not alias `Deref` (spec and exec). | no | `weft-verified places.rs`, `places_link.rs` |
| m5 | Field steps alias without equal ids (spec and exec). | no | `weft-verified places.rs` (`lemma_step_class`), `dataflow_link.rs`, `places_link.rs` |
| m8 | Sides of different splits do not alias (spec and exec). | yes | `examples.rs`, `places_link.rs` |
| m9 | The same side of one split does not alias itself (spec and exec). | no | `weft-verified places.rs`, `places_link.rs` |
| m10 | The two sides of one split alias (spec and exec). | no | `weft-verified places.rs`, `examples.rs`, `places_link.rs` |
| m12 | `overlaps` checks only that `p` can be a prefix of `q` (spec and exec). | yes | `footprint_link.rs` |
| m13 | `within` takes the elements step as within a split side (spec and exec), and the lemmas of `places.rs` that then fail (`lemma_within_transitive`, `lemma_cover_invalidates_more`) are dropped. | yes | `footprint_link.rs` |
| m14 | `inside_stated` does not check that only stable steps follow a plain stated place (spec and exec). | yes | `footprint_link.rs` |
| m15 | `overlaps_wild` compares the places, not the outermost wildcard bases, outside a one-place wildcard place (spec and exec). | yes | `footprint_link.rs` |
| m6 | Model: `lkills` without the unstable step. | yes | `borrowing layout_examples.rs`, `places_link.rs` |
| m7 | Model: only `Kid` steps are unstable. | yes | `borrowing layout_examples.rs`, `borrowing layout_proof.rs`, `examples.rs`, `places_link.rs` |
| d1 | Spec only: the fixpoint does not enter a kill node (`spec_closed`). | no | `weft-verified dataflow.rs` |
| d2 | Spec only: `spec_closed` has no propagation rule. | no | `weft-verified dataflow.rs` |
| d3 | `propagate` and `spec_edge` follow only the first successor (spec and exec). | yes | `dataflow_link.rs` |
| d4 | Model: the B1 `killed` also kills through shared arguments. | yes | `dataflow_link.rs` |
| d5 | Model: `strict_child` also holds for the group itself. | yes | `dataflow_link.rs`, `examples.rs` |
| l1 | A dropped `multi` continuation can resume (spec and exec). | yes | `lifecycle_link.rs` |
| l2 | `consume` accepts an `Aborted` value (spec and exec). | yes | `lifecycle_link.rs` |
| l3 | `drop_now` does not abort a fresh `multi` continuation (spec and exec). | yes | `lifecycle_link.rs` |
| l4 | Model: a used `once` continuation can resume. | yes | `lifecycle_link.rs` |
| l5 | Model: `do_return` does not mark the dropped `once` record used. | yes | `lifecycle_link.rs` |
| l6 | `unwind` also runs `on abort` for a consumed value (spec and exec). | yes | `lifecycle_link.rs` |
| l7 | `drop_now` makes an aborted record `once` (spec and exec). | yes | `lifecycle_link.rs` |
| l8 | `unwind` runs `on abort` for a type with no `on abort` (spec and exec). | yes | `lifecycle_link.rs` |
| w1 | `edge_errors` does not check the cleanup side of a normal edge (exec only). | no | `weft-verified ir_wf.rs` |
| w2 | Spec only: `spec_term_ok` lets a cleanup block end with any terminator (no V3). | no | `weft-verified ir_wf.rs` |
| f1 | `write_through` gives `writes_via` with no `below` check (exec only). | no | `weft-verified factgen.rs` |
| c1 | `cell_errors` does not check that the local of a use has a cell (exec only). | no | `weft-verified ir_cells.rs` |
| c2 | `cell_errors` does not check the state of a root against the state at the end of its predecessor (exec only). | no | `weft-verified ir_cells.rs` |
| c3 | `cell_errors` walks into a block that is not a root a second time, from another edge (exec only). | no | `weft-verified ir_cells.rs` |
| t1 | `temp_errors` accepts a temporary with two `Live` statements (exec only). | no | `weft-verified ir_temps.rs` |
| e1 | `embed_errors` does not check that the checker invalidates below a mutable argument (exec only). | no | `weft-verified ir_embed.rs` |
| e2 | `embed_errors` does not check for a use where the variable can be unbound (exec only). | no | `weft-verified ir_embed.rs` |
| e3 | `spec_facts_ok` drops the rule that the checker invalidates below a mutable argument. | yes | `embed_link.rs` |
| e4 | `unbound_nodes` does not start `unb` at a node that ends a variable. | no | `ir_embed.rs` |
| e5 | `spec_bound_ok` drops the rule that `unb` holds at a node that ends a variable. | yes | `embed_link.rs` |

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
* The B1 condition `ret_ok` in `facts_ok`. It is false for some accepted
  programs (see "Hypotheses").
* The glue in `crates/weft-check/src/rules.rs` that builds `succ`, `gen` and
  `kill` from the facts, and the evidence search. `invalid_at` and
  `invalidates_in_model` state what the glue must compute.
* The places of sema in the B3 link. `thm_rule3_layout_sound` reads model
  places through a decoding of steps. The link does not prove that sema
  builds those exec places.
* A reference with more than one place. The checker allows a list of places
  per reference. The B1 model has one group per reference.
* Stability that does not come from the type.
* Closures, handlers and continuations in the dataflow link. Soundness
  (`thm_lfp_annotation_checks`) excludes `MkClosure` and `Invoke`. The
  `gen` of the link has no effect footprints (`performs_at`, `footprint`).
* `spec_overlaps` and `spec_within` have a model meaning only in the
  soundness directions, and `within` only with `same_stab` (see "L1b.
  Limits"). The rules of `spec/weft.dl` that use them are not linked to a
  model theorem: the link does not prove that W0405 or the signature cover
  makes a program safe.
* The other analyses that use `propagate`: moves, linear liveness, `multi`.
  The effects model has its own checker. The link does not connect the two.
* The interpreter glue around the exec records. When the exec API refuses
  an operation, the interpreter stops with a fault: `consume_lin`
  (`crates/weft-interp/src/machine/exec.rs`) for a consume of a finished
  value, and `unwind_lin` (`machine/effects.rs`) for a live value with no
  `on abort`. Tests in `crates/weft-interp/tests/guards.rs` check this. The
  link does not prove it.
* `Continuation` and `Linear` derive `Copy`. The link assumes one exec record
  per model record. The interpreter must not copy a record.
* `modes.rs`.

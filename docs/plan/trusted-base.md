# The trusted base of a proved verdict

This document lists the code that is not proved between a source program and a
"proved" verdict of `weft check --proof-coverage` (or `--require-proof`). The goal of
track P is to prove the soundness against the real implementation, the fact generator
included, not only against the models. Each item below is a part of that gap.

Read `proofs/README.md`, `proofs/link/README.md` ("The glue and its hypotheses", "What
stays only tested") and `docs/plan/core-ir.md` 6 for the proofs that exist.

## The path of a verdict

1. The front end (`weft-syntax`, `weft-sema`: the type pass `thir/typeck`) gives the
   typed program.
2. The IR builder (`weft-sema/src/irbuild`) gives the core IR (`weft-ir`).
3. The analysis and the fact generator (`weft-sema/src/analysis`,
   `weft-sema/src/factgen`) give the facts of each function (`FnFacts`).
4. The checker (`weft-check/src/rules.rs`) gives the facts to verified decisions
   (`crates/weft-verified`) and puts the results into `Violations`. The driver gives
   each violation an error diagnostic.
5. The certificates (`weft-check/src/proof.rs`) build the mirrors of each body
   (`factgen::embed`, `factgen::eff_embed`) and run the verified checks on them. If
   all checks pass, the theorems of `proofs/link` apply: the facts have no error of the
   spec, and no run of the model of the mirror has UB.

A "proved" body is a body where step 5 passes. The theorems are about the facts and
about the runs of the mirror. They are not about the runs of the IR. The items below
are the steps that connect them.

## Kinds of risk

Each item has one of these risks:

- **Wrong proof**: a bug can give a "proved" verdict for a body that has UB or an
  error of the spec. This is the risk that track P must remove.
- **Lost body**: a bug can only make a body leave the fragment (a verified check
  refuses it). The verdict stays sound.
- **Wrong accept**: a bug can make the checker accept a program with an error, but no
  certificate says "proved" for that error.
- **No effect on the verdict**: a bug changes only a test, a text or the work.

## The inventory

### T1. The facts against the IR (`facts_ok`)

- **Files**: `crates/weft-sema/src/factgen/` (`templates.rs`, `instantiate.rs`,
  `frames.rs`, `handlers.rs` and the other files), `crates/weft-sema/src/analysis/`.
- **What it does**: it gives the facts of each node: `points_into`, `mutates_at`,
  `rebound_at`, `uses`, `cfg_edge`, the effect facts and the others.
- **Risk**: wrong proof. All link theorems take the facts as given. If the facts lose a
  mutation, no certificate can see it. `facts_ok`, `bound_before_use` and `no_gen_kill`
  are hypotheses of the link.
- **Status**: open. Tests only: the sema unit tests, the corpus, the lints of
  `crates/weft-check/tests/hypotheses.rs`, and the Lean check `FactsOf` of track M
  (`proofs/lean`, stage M4 part 2), which checks some templates of `docs/ir.md` 6.4 on
  the corpus. A mirror that passes `ir_embed::embed_errors` makes `facts_ok` a lemma
  for the facts of the mirror (L2-IR), but not for the IR.
- **Dynamic check (the fact oracle)**: `--fact-oracle` (`crates/weft-interp/src/oracle/facts.rs`,
  `docs/ir.md` 8.5) compares the facts with a run of the IR. The covers C1 to D4 and
  A3 to A5 compare one event of the run with the facts of one node. C6, the fault cover
  (`oracle/facts/fault.rs`), compares the result of the run with the result of the
  checker. When a tracked frame reads or writes a freed cell (a dangling reference:
  through a place, the elements of a `Vec` or a slice, or the target of a box or an
  `Rc`; each accessor of the heap records it, also when the access fails), or a cell
  whose life ended while its slot stays (a local with a copy value after the end of
  its scope, or an `Rc` object that a weak handle keeps after its last strong handle
  goes: `Heap::is_ended`), a frame
  that was alive at the free must have an error of memory safety (W0301, W0302,
  W0304, W0312, W0402, W0405, W0703, W0203, W0204) in its facts, at a node of its
  path from the free to now. The frames are the frame of the read, the frames below
  it, and, for a clause frame, the frames of the continuation of its run. For a
  rejected program, an error at any node that the run went through is also
  sufficient, and a program that another check rejects (a rule of the summaries)
  passes too (`fault_rejected`). For an accepted program the facts have no error, so each read of a
  freed cell is a failure. If no frame has the error, the facts lose an event that the run shows, and the message names
  the fact: no `invalidated_at` at the free, a `rebound_at` that ends the
  invalidation, or no `uses` of the invalid variable. C6 sees the class of defect that
  a check of one node cannot see: an event at the wrong node or in the wrong order
  (hole-hunt round 20: a clause stores `&u[0]` in `h.r` and then frees `u`, and the
  facts put the store after the free). It sees only the runs that read a freed cell;
  with `--oracle` a change of the length of a `Vec` frees the old buffer, so it sees
  a read through a reference into it too. It does not check a read when no frame was
  alive at the free (`fault_skipped`). The test
  `a_read_of_a_freed_cell_needs_an_error_in_the_facts`
  (`crates/weft-interp/tests/fact_oracle.rs`) runs the programs of
  `crates/weft-interp/tests/fault_cover`. `KNOWN_C6` lists the programs that fail now,
  with the reason; the list must only get shorter.
- **To close it**: a semantics of the IR (the Lean machine of track M) and a proof that
  the facts of each template hold on the runs of the IR (`FactsOf` as a theorem, not
  as a check). This is the largest item. It is a track of its own.

### T2. The instructions of the mirror against the IR

- **Files**: `crates/weft-sema/src/factgen/embed.rs` (the borrowing mirror),
  `crates/weft-sema/src/factgen/eff_embed.rs` (the effects mirror).
- **What it does**: it builds a mirror of each body: one instruction for each fact
  node, the groups of each variable, the held reference of each load, the slots and the
  tokens of the effects mirror.
- **Risk**: for the facts, lost body only. The verified checks compare each mirror with
  the facts of the checker (`ir_refine::refines`, `eff_refine::eff_refines`,
  `embed_errors`, `accepts`, `held_ok`, `stores_ok`, `rc_ok`, `eff_check`,
  `eff_rest`, `eff_moves_rest`). For the runs of the IR, wrong proof: no check compares
  an instruction of the mirror with the IR statement at its node ("not validated: the
  instructions of the mirror against the IR", L2-glue). The value that a binding of the
  mirror gives is the value of the IR only by the construction of the glue.
- **Status**: open.
- **To close it**: a verified check of each instruction against a mirror of the IR
  statement at its location (the node keys of `factgen::stores::node_keys` give the
  location): for example a `Borrow { dst, x }` only at a node whose IR statement is
  `l = &p` with `dst` a variable of `l` and `x` the root of `p`. This needs a verified
  form of the IR statements (as `weft_ir::verify` gives for V1 to V7), and a semantics
  of the IR for the proof of the simulation.

### T3. The records of `FnFacts::tables` and `FnFacts::eff_tables`

- **File**: `crates/weft-facts/src/lib.rs` (`tables`, `eff_tables`).
- **What it does**: it gives the verified checks the records of the facts (places,
  variable flags, kinds of the roots and of the tasks, handlers). The macro `tables!`
  gives each relation the field of the same name.
- **Risk**: wrong proof, but small. Before the fix, a wrong field of a copy (for
  example `linear` from `once`) gave the verified checks and the spec the same wrong
  facts, so the agreement tests did not see it.
- **Status**: closed. `FnFacts` keeps each record in the verified type, and no field
  is copied:
  - `FnFacts::places` is a list of `weft_verified::tables::TPlace` (`PlaceInfo` is
    this type), and `Tables::places` is a reference to this list.
  - The flags of a variable are the field `VarInfo::flags`, of the verified type
    `VarFlags`. `Tables::vars` holds the record of each variable as a whole.
  - The record of a handler is the field `HandlerInfo::rec`, of the verified type
    `THandler`. `EffTables::handlers` holds a reference to the record of each handler.
  - The kind of a root and of a task is the field `kind`, of the verified type
    `RootKind` or `TaskKind`. `Tables::root_kinds` and `Tables::task_kinds` hold it as
    a whole.
  The fact generator writes these records, the verified checks read them, and the
  text of the spec (`bridge::each_fact`) reads the same tables. What is left is the
  choice of the record field of each info record: each info record has one field of
  its verified type, so the compiler refuses a wrong field.
  `crates/weft-check/tests/copies.rs` compares the rows with the bridge, and
  `crates/weft-check/tests/fact_text.rs` compares the text with the tables (T4).

### T4. The text of the Datalog facts

- **File**: `crates/weft-check/src/bridge.rs` (`each_fact`, the `Display` of the ids,
  the names `once_var` and `std_effect`).
- **What it does**: it writes the facts as text for the spec runner, `weft facts` and
  the Lean tools.
- **Risk**: no effect on the verdict. The verified checks read the tables, not the text.
  A bug can make the agreement tests or `tools/spec-agree.sh` wrong.
- **Status**: closed by a test. `crates/weft-check/tests/fact_text.rs` reads the text
  of `bridge::facts_text` back with the Datalog parser
  (`crates/weft-check/tests/common/read_back.rs`). It reads each id from its prefix
  and compares each relation with the field of the tables of the same name, for each
  component of the corpus, before and after the prune step. A relation of the text
  that the test does not read is a failure too. The flags of the places
  (`unstable`, `wildcard`, `one_place`, `param_rooted`) and `fork_task` are compared
  with the steps and the kinds of the tables directly; `step_alias` and `step_within`
  with the verified `input_facts::step_pairs`. `agreement_random.rs` runs the same
  comparison on random facts. A swap of two names in `each_fact` (for example the
  flag of `once_var` from `linear`) fails the test.

### T5. The home of each variable of the facts (`homes_of`)

- **File**: `crates/weft-sema/src/factgen/embed.rs` (`homes_of`, `mirror_homes`).
- **What it does**: it gives each variable of the facts the root whose storage holds its
  value: the root of the place of its owner in the facts (`owner(Rt, V)`).
- **Risk before**: wrong proof in one case. `homes_of` and the roots of the stores
  (`factgen::stores::target`) both read `Roots::local_roots`. A wrong root of a local
  moved both in the same way, and `stores_ok` did not see it.
- **Design (as built)**: the homes are the owner rows of the facts that the checker
  reads, and a verified check compares them with these rows.
  1. `homes_of` reads the owner rows (`owner(Rt, V)`) and the place records of the facts,
     not `Roots::local_roots`. A variable with owner rows of two roots gets no home.
  2. The verified `ir_held::homes_owned` (`r == spec_homes_owned`) checks one pair for
     each variable of the facts with a mirror variable: its home is `Some(x)` exactly
     when an owner row of the variable has a place with the root `x`
     (`spec_home_owned`). So a variable with an owner has its home, and a variable with
     no owner has no home.
  3. The verified `mirror_homes` makes the homes of the mirror from all the pairs. A
     pair with no home is a claim too: the facts do not own its variable, so its mirror
     variable has no home. A mirror variable of a local joins its versions, and each
     version has the owner row of the local (the owner rows come before
     `Holders::finish`, `factgen/mod.rs`, PR #388), so the versions agree. A mirror
     variable with a version that has an owner row and a version that has none makes
     the pairs disagree, and the body is out (`HOMES_FAIL`). Before PR #388 only the
     first version had an owner row, and a relaxation (`ir_held::named_pairs`, now
     removed) gave only the pairs with a home to `mirror_homes`.
  4. The verified `cert::borrowing_cert` runs `homes_owned` and `mirror_homes` on each
     mirror (verdicts `Owners` and `Homes`, `OWNERS_FAIL` and `HOMES_FAIL` in
     `weft_check::proof`).
  5. `proofs/link/src/homes_link.rs`: `thm_homes_owned` gives, from the checks, that the
     mirror variable of each pair has the home `x` exactly when the facts own the
     variable of the facts of the pair at `x` (so a variable with no owner row gives no
     home), and that a mirror variable with the home `x` has a variable of the facts
     owned at `x`, or is a new parameter of the glue with the root `x`
     (`spec_fresh_root`). `thm_glue_w0301_owned` is `thm_glue_w0301_via` with these
     premises, and `cert_link::thm_cert_borrowing_body` uses it.
- **Status**: narrowed to T1, not closed. The homes are now exactly the owner rows of
  the facts (verified, with no relaxation), and a wrong owner row with the right roots
  of the stores is refused (the corpus test
  `ir_stores::the_homes_are_the_owner_roots_of_the_facts_and_a_wrong_root_is_refused`).
  On the corpus, 616 pairs have no owner row (references, results and temporaries, and
  locals with no root), and no mirror variable mixes a pair with a home and a pair with
  no home: the exact check changes no proof coverage.
  But the fact generator makes the owner row of each local from `Roots::local_roots`
  too (`factgen::mod`, "Each local with a root owns it"), so a wrong root in that table
  still moves the owner rows and the roots of the stores in the same way, and `stores_ok`
  does not see it. α (`factgen::alpha::alpha`) reads the same table. That case is now a
  wrong fact of the checker (its `frees_at` reads the owner rows), part of T1.
- **To close it**: a source of the root of each local that does not read
  `Roots::local_roots`, for example a verified map from the IR locals to the roots (with
  T2).

### T6. The mirror variable of each variable of the facts (`Mirrored::vars`)

- **File**: `crates/weft-sema/src/factgen/embed.rs` (`Mirrored::vars`, `refinement`).
- **What it does**: it maps each variable of the facts to a variable of the mirror. The
  versions of a local that a join uses together share one mirror variable.
- **Risk**: lost body for the facts: `ir_refine::refines` holds for the map that it is
  given, so the map is only a witness. The homes of the mirror come from the pairs of
  this map (`mirror_homes`), and `ir_held::homes_owned` checks the home of each variable
  of the facts (T5). A map that joins variables with other owner roots makes the pairs
  disagree, and the body is out (`HOMES_FAIL`).
- **Status**: open (a witness).
- **To close it**: part of T2 and T5.

### T7. The bindings of a home against the stores of the IR

- **Files**: `crates/weft-verified/src/ir_stores.rs` (`stores_ok`),
  `proofs/link/src/stores_link.rs`.
- **What it does**: each binding of a variable with the home of a root that a load reads
  has a store of the IR into that root, and each such store is explained by the mirror.
- **Risk**: closed by `stores_ok` and `thm_ir_trace_slot_trace`.
- **What stays**: right after a call that changes a root (`spec_after_call`), the glue
  gives a choice of values for the binding (`factgen::embed::call_stores`). That the
  callee leaves one of these values in the cell is glue (T2).

### T8. The list of the stores of the IR is complete

- **File**: `crates/weft-sema/src/factgen/stores.rs` (`ir_stores`, `written`,
  `target`, `to_verified`).
- **What it does**: it lists the writes of the IR at the nodes of a mirror, with the
  root that each write can hit.
- **Risk**: wrong proof. A write that the list does not have is not in the premise of
  the IR traces, and `stores_ok` can not see it. `to_verified` drops a store of a value
  with no reference: correct for the cell abstraction, but it depends on the type of
  the place (`props::ir_has_refs`).
- **Status**: partly closed. `written` has no default arm now: the matches name each
  kind of statement and each kind of terminator, so a new kind does not compile until
  it has its stores. A node whose key names no block or no statement, or a pair of a
  terminator and a phase that the list does not know, gives a store
  `StoreTo::Unknown`, which `to_verified` gives as `StoreRoot::Any`: a store that can
  write each root. So `stores_ok` refuses the mirror if a load reads a root. Before, such
  a node gave no store, with no error. The known pairs are the pairs that the node
  table gives on the corpus. The tests: `a_location_that_the_list_does_not_know_is_a_store_to_each_root`
  and the corpus test of `crates/weft-check/tests/ir_stores.rs` (no store of the corpus
  is unknown).
- **What stays**: the list of the writes of each known pair is glue, tested against
  the bindings of the facts and against α. These statements write no store in the
  list: `Drop`, `Consume` and `Uninit` (the place has no value after them; the facts
  give the move), `Bounds`, `Mention`, `Print`, `UnwindValue` and `UnwindKont`.
- **To close it**: a verified form of the writes of each IR statement (with T2).

### T9. The variable of a store through a reference (`StoreRoot::Via`)

- **File**: `crates/weft-sema/src/factgen/stores.rs` (`to_verified`).
- **What it does**: for a write through a reference in a local, it chooses the one mirror
  variable of that local that the node uses. The store can hit each root of the groups
  of that variable.
- **Risk**: wrong proof. If the variable does not hold the reference that the IR writes
  through, the list does not have the root of the write.
- **Status**: closed. The verified `ir_stores::via_ok` checks that the variable has each
  root that the facts change at the node (`mutates_at`), and
  `thm_fact_trace_ir_trace` of `proofs/link/src/stores_link.rs` gives the premise from
  the facts (T1), not from the choice. The check found a wrong choice in the corpus: a
  place with a second step through a reference (`(*(*out)[0]).o` in `put_o` of
  `tests/programs/165_store_through_held_ref.wf`). The glue now gives `Any` for such a
  place.
- **What stays**: the map from the nodes of the mirror to the nodes of the facts. It is
  the node table of the fact generator (part of T1), which also gives the IR location of
  each store.

### T10. The value of a binding at a store

- **File**: `crates/weft-sema/src/factgen/embed.rs`.
- **What it does**: at a store of the IR into a root, the mirror binds a variable with
  that home. Its value is the value of the mirror instruction.
- **Risk**: wrong proof for the runs of the IR. That the value is the value that the IR
  writes is the premise "at a store, a binding puts its value into the cell" of the IR
  traces.
- **Status**: open (part of T2).

### T11. The glue from the verified results into `Violations`

- **Files**: `crates/weft-check/src/rules.rs` (one `extend` for each relation),
  `crates/weft-check/src/bridge.rs` (`violation_keys`), `crates/weft-check/src/driver.rs`
  (`cover`, `Checked::ok`).
- **What it does**: it puts the results of the verified decisions into the fields of
  `Violations`. The verified `verdict::uncovered` makes sure that each violation has an
  error diagnostic (`thm_cover`).
- **Risk**: wrong accept for the codes with no certificate. For W0301 and the effects
  codes the certificates read the facts, not `Violations`, so a lost violation gives a
  disagreement, not a proved body. `rules::invalidation` is verified as one function
  (`thm_checker_errors`) up to its `extend`.
- **Status**: open. The agreement tests check it.
- **To close it**: a verified type for `Violations` that the verified decisions fill, so
  that the glue has no copy.

### T12. The composition of the certificates

- **Files**: `crates/weft-verified/src/cert.rs` (`borrowing_cert`, `effects_cert`),
  `proofs/link/src/cert_link.rs`, `crates/weft-check/src/proof.rs` (`borrowing`,
  `effects`, `one`, `fit`).
- **What it does**: it runs the verified checks in order and gives a status for each
  body.
- **Risk**: closed for a wrong proof. The verified `cert::borrowing_cert` and
  `cert::effects_cert` run all the checks of a certificate on one component: the
  copies of the rows, the gen sets before and after the prune step, the prune step,
  the cover, the rest, and the checks of each body. Their postconditions
  (`spec_borrowing_cert_ok`, `spec_effects_cert_ok`) give the hypotheses of the glue
  theorems for each body with the verdict `Proved`. `proof.rs` gives the status `Ok`
  only for that verdict. The theorems of `cert_link.rs` state the claim from the
  verdicts alone: `thm_cert_borrowing_body` (`thm_glue_w0301_via`: no W0301 error of
  the facts at a node of the body or at a node in no body, and no fact trace of the
  mirror has UB), `thm_cert_borrowing_rc` (`thm_ir_rc_no_ub_checked`),
  `thm_cert_borrowing_all` (`thm_copies_w0301_pruned`, when each body of the component
  is proved), `thm_cert_effects_body` (`thm_glue_tokens`) and `thm_cert_effects_all`
  (`thm_copies_effects_pruned`). The mutations `tc1` to `tc13` of `proofs/link`
  remove a check or change an input of `cert.rs`.
- **Holes that the change closed**:
  - The homes of a mirror were not checked against `spec_homes_of`. When the pairs of
    the glue gave two homes to one mirror variable, `factgen::embed::mirror_homes` gave
    no home to each variable, and the body could still be proved (for example with no
    load). `thm_glue_w0301_via` needs `spec_homes_of`. Now `borrowing_cert` computes
    the homes from the pairs with the verified `ir_held::mirror_homes`, and a body
    whose pairs do not agree is outside (`HOMES_FAIL`).
  - `thm_glue_w0301_pruned` and `thm_glue_effects_all` need the cover of exactly the
    maps of the bodies. The glue gave the maps in its own order. `effects_cert` now
    checks that body `k` has map `k` when each body has a map (`maps_fit`), and that
    the component has a body.
- **What stays**: the inputs are glue: the mirrors (T2), the maps (a witness that the
  checks validate), the pairs and the homes of the facts (T5, T6), the stores of the
  IR (T8, T9). `proof.rs` still chooses the kind (`Rejected`, `Disagreement`,
  `Outside`) and the text of a status that is not `Ok`: no effect on the verdict.
- **Status**: closed.

### T13. The standard library specs of Verus and the tools

- **Files**: the `vstd` specs of `String::eq`, `str::as_bytes` and `encode_utf8`
  (`crates/weft-verified/src/eff_names.rs`, `sorted.rs`); Verus, Z3, `rustc` and the
  Lean kernel.
- **Risk**: wrong proof if a spec of `vstd` is wrong. This is the base of each proof.
- **Status**: trusted. It is not in the scope of this repository.

### T14. Other glue with no effect on the verdict

- The hints of the W0301 search (the ranks, `Ctx::region`): verified checks of the hints
  run, and the hints change only the work.
- The evidence of a diagnostic (`first_labels`, `whole_labels`): only the text.
- The interpreter glue around the exec records (`consume_lin`, `unwind_lin`): not on the
  path of the checker.
- The mirrors that `weft_ir::verify` builds for V1 to V7 and V12: the Lean rules of
  stage M1 check the same rules.

## Order of work

The items with a risk of a wrong proof, from the smallest to the largest: T9 (closed),
T12 (closed), T5 (narrowed to T1), T8 (partly closed), T3 (closed), then T2, T10 and T1. T1 and T2 need a semantics of the IR (track M).

# ADR 0018: Language soundness in Lean 4 (Track M)

Status: accepted (Mark, 2026-12-05: start M0 to M2 now; a deadlock is UB; Mathlib is
allowed). Date: 2026-12-05. Merged as 0017 in PR #243; renumbered to 0018, because ADR
0017 is the dead capability fault (DEADCAP). Plan: `docs/plan/lean-soundness.md`.

## Context

Phase 1 gate 1a asks for mechanized soundness. Track P proves it in Verus, in three
layers:

1. `proofs/borrowing` (B1 to B5) and `proofs/effects` (E1 to E5) prove that a checker
   for a small abstract machine has no UB. Each machine is a model of one part of the
   language.
2. `proofs/link` (B6, L2 to L5) proves that the exec core in `crates/weft-verified`
   agrees with these models.
3. The fact generator and the glue are linked step by step (P2, P4, L4, L5, the gaps of
   `proofs/link/README.md`).

This chain proves "the checker enforces the rules of the models". It does not prove
"a Weft program that the checker accepts cannot go wrong". Three gaps stay:

- **G-compose.** The borrowing machine and the effects machine are separate. No theorem
  covers a program that uses references, handlers, linear values and tasks together.
  The interactions (a reference captured by a continuation, a `multi` copy of a frame
  that holds a borrow, a task that performs) are the places where review rounds found
  most bugs (`docs/plan/core-ir-inputs/root_causes.md`).
- **G-values.** The models have no values and no types. Nothing proves that a well-typed
  operation gets operands of its type, that a `match` finds a variant, that a generic
  instance is sound, or that `Rc`/`Box`/`Weak` keep their invariants.
- **G-adequacy.** Nothing proves that the models describe the real dynamic semantics.
  The dynamic semantics is the reference interpreter on the core IR (`docs/ir.md`,
  `crates/weft-interp`). The models are only claimed to copy it (`docs/ir.md` 1.2).

These are questions of language metatheory: progress and preservation over the full
semantics, with inductive definitions of large mutually recursive judgments. Verus is
a good tool for exec code against a spec, which is what Track P does. It is a poor tool
for large inductive metatheory: its `spec` language has no inductive predicates with
rule induction of the Lean or Coq kind, and its SMT automation becomes slow and fragile
on proofs by cases over many constructors. Lean 4 has inductive families, structural
and well-founded recursion, rule induction, tactics for case splits, and executable
definitions (a Lean definition can run on test inputs).

## Decision

1. We add **Track M** (metatheory): a Lean 4 formalization of the Weft core IR and a
   proof of type soundness, in a new directory `proofs/lean/` (a Lake project). The
   stage ids are `M0`, `M1`, and so on, so that they do not clash with the link names
   L1 to L5 of `proofs/link`. Track M does not replace Track P. Verus stays the tool for
   proofs about Rust code.
2. **The object language is the core IR**, not the surface syntax. The IR is the one
   form that the fact generator and the interpreter share (`docs/ir.md` 1.5, rule 7).
   The surface to IR lowering stays tested (the engine differential, the gate) and is
   out of the first theorem.
3. **The dynamic semantics is an executable Lean definition** of the IR machine:
   frames, cells, the heap with allocation stamps, handlers, continuations, the
   unwinder and the scheduler. It must agree with `weft-interp` on the corpus
   (a differential test in CI). This closes G-adequacy by test. It is not a proof:
   the interpreter is Rust code that no proof covers.
4. **The static semantics is the Datalog spec.** A generator translates
   `spec/weft.dl` into Lean inductive predicates (`proofs/lean/Weft/Spec/Gen.lean`).
   CI fails if the generated file is not up to date, as `proofs/link/check-copies.sh`
   does for the Verus copies. The spec uses stratified negation (`!same_one`), so
   the generator also emits the strata. A generic Datalog evaluator in Lean, proved
   to compute the stratified model, runs the generated rules on facts. It is a third
   checker next to `weft-check` and the spec runner (`weft agree`), and CI compares it with them on
   the corpus. The typing rules of `typeck` that are not in the spec
   (value types, generics, exhaustive `match`) get a hand-written Lean judgment that
   follows `docs/ir.md` 2.3 and 2.4.
5. **The fact generator is a relation, not a proof target of Track M.** Lean defines
   `FactsOf ir facts` from the templates of `docs/ir.md` (the same spec as the Verus
   functions `spec_end_scope`, `spec_call_reads`, and so on). A decision procedure for
   `FactsOf` runs on the facts that sema emits for the corpus. The proof that the Rust
   fact generator meets the Verus specs stays in Track P.
6. **The main theorem** (M-SAFE): for an IR program `p` that is well-formed (V1 to V21),
   well-typed, and has facts `f` with `FactsOf p f` and no violation in `f` under the
   generated spec, each reachable state of the machine is a final state, a state that
   can step, or an allowed stop (a panic, an `assert` failure). It is never a UB
   state. A deadlock is UB: Weft must prevent deadlocks, so M-SAFE includes a
   progress theorem for the scheduler. The proof is syntactic: a typing of
   machine states, preservation and progress, as the Verus models do with
   `inv(s, ss)`.
7. **The Verus models become corollaries.** For each model (B1, B1m, B3, B4+, the
   effects machine) Track M proves a simulation: each run of the Lean machine projects
   to a run of the model, and the projection of the checked program passes the model
   checker. The Lean copy of each model is a hand transcription. A table in
   `proofs/lean/MODELS.md` maps each Lean definition to its Verus definition, and a
   differential test runs both on the same small inputs (the vacuity examples of each
   Verus crate, exported as JSON).
8. **Rules for Lean proofs**, the same as for Verus: no `sorry`, no `admit`, no new
   `axiom`, no `native_decide` and no `implemented_by` in a proof. CI runs
   `#print axioms` on each main theorem and allows only `propext`, `Quot.sound` and
   `Classical.choice`. Each theorem has vacuity guards and a mutation table, as in
   ADR 0008.
9. **Order.** Stages M0 to M2 start now, next to Track P (Mark, 2026-12-05): they do
   not touch the Rust checker or the Verus proofs. Stages M3 and later start when the
   Track P implementation links are done (the open items of
   `proofs/link/README.md`). Phase 2 (the native
   compiler) does not wait for Track M. The Lean semantics becomes a reference for the
   compiler differential tests of Phase 2.

## Options that we did not take

- **Only Verus.** We could write the full semantics as Verus `spec` code. The models in
  `proofs/` show that this works for one part at a time. A composed semantics with
  values, generics and the full effects machine needs large inductive judgments, and
  each change of a case would need SMT tuning. We expect it to cost more and to be less
  stable than Lean.
- **The surface language.** A theorem about the surface would also cover the lowering,
  but the surface has more than 30 forms with implicit order, temporaries and cleanup
  (`docs/ir.md` 5). The IR has 11 statement kinds, 18 terminator kinds and 10 rvalue
  kinds, and it makes cleanup, capabilities and continuations explicit. The lowering is a better target for a later stage (M-ELAB) or
  for translation validation per program.
- **Iris (Coq/Rocq) or Iris-Lean, semantic typing.** A logical relation in separation
  logic is the RustBelt method. It handles unsafe code and higher-order state well. Weft
  has no `unsafe`, and the Verus models already show that a syntactic invariant works
  for groups and for the effects machine. Iris-Lean is not mature yet. We keep this as
  the fallback for tasks (stage M10) if the syntactic proof of task separation becomes
  too large.
- **Aeneas (Rust to Lean).** Aeneas translates safe Rust into Lean. It could prove the
  Rust fact generator in Lean. Track P already does this in Verus, and two proof tools
  for one Rust crate would double the sync work. We look at it again only if a part of
  sema is too hard for Verus.
- **Batteries only.** Mathlib makes CI slower. We allow it (Mark, 2026-12-05), because
  its finite sets, maps and order theory save work in the proofs. CI caches its build.
- **A deadlock as an allowed stop.** This makes M10 smaller, but Weft must prevent
  deadlocks (Mark, 2026-12-05). If M10 finds a program shape that the checker accepts
  and that can deadlock, it is a soundness hole: a GitHub issue and a new static rule.
- **Hand-written Lean rules for the checker.** Without the generator, the Lean rules and
  `spec/weft.dl` can drift with no error. ADR 0002 already lists nine places for each
  rule change. The generator adds one more, but it is automatic.

## Consequences

- ADR 0002 gets a tenth place for a rule change: run the generator and fix the Lean
  proofs that break. A rule change that breaks M-SAFE is a soundness bug or a missing
  lemma. CI shows which one.
- A change of the IR (`docs/ir.md` 3) or of the interpreter must keep the Lean
  differential test green. The test compares what a run can observe (the printed
  output, the result, the fault kind, the order of `on abort` runs) and names the first
  program where the two machines differ.
- Each model of `proofs/` has two copies (Verus and Lean). The table and the
  differential test of decision 7 keep them in step. If a Verus model changes, the
  Lean simulation proof shows the difference.
- CI gets a Lean job (`lake build` and the axiom check), cached by the toolchain hash.
- The trust base of gate 1a becomes: the Lean kernel, the Verus/Z3 trust base, the
  Datalog-to-Lean generator (small, reviewed, and tested on the spec), and the tests
  for the parts that are only tested (the lowering, the glue that the gaps of
  `proofs/link/README.md` list).

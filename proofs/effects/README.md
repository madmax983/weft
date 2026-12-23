# Algebraic effects: soundness, machine-checked in Verus

A formal model of Weft's algebraic effects (lexical handlers, capability passing,
`once` and `multi` continuations, `fail` operations with no continuation, linear values with `on abort`, cancellation) with a
[Verus](https://github.com/verus-lang/verus) proof that the effect checker is sound.

```
verification results:: 268 verified, 0 errors     (~20 s)
```

No `assume`, `admit`, `external_body` or extra axioms. Every theorem quantifies over
all executions of all checked programs.

## Status

| Milestone | Theorem | File | Status |
| --- | --- | --- | --- |
| E1. Effect safety | `e1_effect_safety` | `src/lexical.rs` | verified |
| E2. One-shot safety | `e2_one_shot_safety` | `src/safety.rs` | verified |
| E3. Abort safety | `e3_abort_safety` | `src/safety.rs` | verified |
| E4. Lexical resolution | `e4_lexical_resolution` | `src/lexical.rs` | verified |
| E5. Multi-shot restriction | `e5_multi_shot_restriction` | `src/safety.rs` | verified |
| All errors | `soundness` | `src/safety.rs` | verified |
| No stuck state | `progress`, `no_stuck` | `src/progress.rs` | verified |
| Made-site rule of a closure (issue #120) | `lemma_made_site_sound`, `lemma_inner_not_dest` | `src/made_site.rs` | verified; linked to `eff_sites::made_site_core` (`proofs/link/src/sites_link.rs`) |
| Clause runs of a call per operation (stage R0z P-OP) | `lemma_filter_keeps_reached`, `lemma_recursion_adds_nothing`, `lemma_recursive_call_sound`, `lemma_param_run_sound`, `lemma_local_multi_no_caller_row` | `src/per_op.rs` | verified; linked to `eff_sites::pass_ops`, `kept_clauses` (`proofs/link/src/sites_link.rs`) |
| No resume in a clause of `fail` (W0504) | `e2_one_shot_safety` (3), `err_resume_fail` in `soundness` | `src/safety.rs` | verified; linked to `eff_embed::resume_allowed` and `rejected_uses` (`proofs/link/src/eff_link.rs`, `thm_w0504_hyp`) |
| Affine values and `once` values as tokens (W0302, W0502, W0503) | `affine_safety` | `src/affine.rs` | verified; linked to `eff_refine::eff_refines` (the token rules) and `eff_check` (`proofs/link/src/affine_link.rs`, `thm_glue_tokens`) |
| Linear uses and values that a call holds (W0302, W0502 of a linear value; W0503, third rule) | `example_lin_kept_accepted`, `example_lin_moved_kept_rejected`, `example_borrow_call_rejected` | `src/affine.rs` | verified; linked to `eff_refine::spec_lin_use_ok` and `spec_held` (`proofs/link/src/affine_link.rs`, `thm_lin_use_sound`, `thm_tok_copy_sound`) |
| A continuation as a value (`Capture`, plan stage F16) | `e2_one_shot_safety` (a capture of a used `once` continuation is `err_resume_used`), `lemma_a_capture`, `lemma_b_capture` | `src/model.rs`, `src/checker.rs`, `src/capture.rs` | verified; linked to `eff_embed::eff_check` and `eff_refine::spec_has_k_use` (`proofs/link/src/eff_link.rs`, `eff_refine_link.rs`) |
| A `resume` that passes up only what the handled body can do (track P, `rups`) | `soundness` (the `idle` frame rule and `above_h` in `inv_a`), `example_rups_checks`, `example_rups_none_rejected`, `example_rups_twice_rejected` | `src/model.rs`, `src/checker.rs`, `src/scope.rs`, `src/rups.rs` | verified; linked to `eff_embed::rups_effects` and `rups_quiet` (`proofs/link/src/eff_link.rs`, `lemma_quiet_body`) |
| A value of a handle site in a kept slot (track P, `kept`, `stops`) | `e3_abort_safety` (a released value), `inv_c` (`lemma_c_step`), `example_keep_checks`, `example_keep_trace` | `src/model.rs`, `src/checker.rs`, `src/kept.rs`, `src/keep.rs` | verified; linked to `eff_embed::eff_check` and `eff_refine::spec_abort_point` (`proofs/link/src/eff_link.rs`, `lemma_abort_rule`, `lemma_inert`) |
| A perform that does not abort: the handler of the body has clauses that resume first (track P, near capabilities, `near`) | `soundness` (`inv_n`, `lemma_n_step`, `step_near`), `example_near_checks`, `example_near_trace`, `example_near_sound` | `src/model.rs`, `src/checker.rs`, `src/near.rs`, `src/near_ex.rs` | verified; linked to `eff_embed::eff_check` (`proofs/link/src/eff_link.rs`: `v_near_clauses`, `v_near_cap`, and the `resume` at pc 0 of a clause in `e_code`) |
| A local copy: a `multi` operation of a local handler copies only its handled body, so a value of the site needs no `on abort` and no `many` (track P, `EFF_MIXED` of the mirror) | `e5_multi_shot_restriction`, `example_mx_checks`, `example_mx_trace`, `example_mx_sound`, `example_mx_copy_rejected`, `example_mx_call_rejected` | `src/mixed.rs` | verified; the mirror is `weft_sema::factgen::eff_embed` (`Tok::Local(_, true)`), checked by `eff_embed::eff_check` |
| Vacuity guards | `example_*` | `src/examples.rs`, `src/dead_copy.rs`, `src/stop.rs`, `src/keep.rs`, `src/fail.rs`, `src/affine.rs`, `src/near_ex.rs`, `src/mixed.rs` | verified |

## The model (`src/model.rs`)

A small first-order abstract machine.

* **Program.** A map from block ids to blocks. A block has a signature and a
  sequence of instructions. Each instruction goes on to the next one, except `Goto`,
  which jumps to one of its targets in the block (a CFG: a branch, a join, a loop;
  track P stage P7). An effect is a sequence of operations, each
  `Once`, `Multi` or `Fail`. A `Fail` operation has no continuation for its
  clause (a `fail`-like operation, W0504): the perform captures the frames
  as for a `once` operation, and the machine has no `resume` step in its
  clause.
* **Signature.** `caps`: the effect of each capability parameter (the effect row).
  `rets`: the capability parameters that the block returns, as closures that capture
  them. `kmode`: `Some(m)` for a clause block, which receives a continuation of mode `m`.
  `lins`: the linear parameters, each with the `on abort` flag of its type. A call
  moves parameter `j` into slot `j` of the callee. `near`: the block is the handled
  body of a handler whose clauses resume first (track P, near capabilities). Its
  last capability is the capability of that handler.
* **Instructions.** `Acquire{slot, on_abort}`, `Consume{slot}`, `Call{block, caps, moves}`,
  `Handle{eff, clauses, body, moves}`, `Perform{cap, op}`, `Resume`, `Capture`, `Return`, `Goto{targets}`.
* **State.** A stack of frames. A code frame has a block, a pc, a capability
  environment `env` (handler ids), linear `slots` (slot to resource id), and, for a
  clause, a continuation id `k`. A handler frame holds a handler id. The state also has
  a resource table (`Live | Consumed | Aborted`, with the `on abort` flag), a
  continuation table (frames, `multi`, `used`), the handler instances (`hinfo`), and a
  pending list for the unwinder.
* **Capabilities are handler ids.** `Handle` mints a fresh id `c`, records the handler
  instance (effect, clauses, handle-site environment) in `hinfo`, and pushes a handler
  frame and the body. The body gets `env ++ [c]`. A call passes capabilities
  explicitly (`Call{caps}`). This is the elaborated form of Weft's implicit capability
  passing. A perform names a capability by index into `env`, so it reaches the handler
  that minted it, not the closest handler of the effect.
* **Perform.** The machine finds the topmost handler frame of `c`. It captures the
  frames from that handler frame up to the top as a continuation, and runs the clause
  of `c` (from `hinfo`, in the handle-site environment) in place of the handler frame.
* **Resume.** Pushes the captured frames on top of the clause frame. The
  continuation becomes used. A used `multi` continuation stays usable, and each
  resume pushes a copy of its frames. A copy shares each continuation that its
  frames hold (one record).
* **Capture.** The clause frame gives its continuation to a value: a closure
  that can resume it (plan stage F16). The step needs a usable continuation
  and moves only the pc: the frame keeps the record, so a return drops a
  fresh continuation as before (the interpreter does the same at the exit of
  the clause frame, `exit_clause`). The model does not follow the value: a
  resume through it is not a step of the model.
* **Return.** A clause that returns with a fresh continuation (not used, `once` or
  `multi`) drops it: its frames go to the pending list (abort). A drop of a used
  continuation does nothing. A body that returns pops its handler frame.
* **Unwinder.** While the pending list is not empty, only the unwinder runs. It takes
  the top pending frame. If the frame holds a fresh continuation, the unwinder
  drops that continuation first (its frames go on top). Then it runs `on abort` for the
  live linear value in the highest slot of the frame, one per step. Then it removes
  the frame. So the order is: top frame first, highest slot first. The slot order is
  static: the embedding of the IR numbers the slots of a frame in the order of its
  unwind chain (`docs/ir.md` 9.5, track P stage P6). Before P6 the order was the
  newest value first (the largest resource id), a dynamic order that a chain cannot
  state.
* **Moves into a call.** `Call{block, caps, moves}` moves the value in slot
  `moves[j]` of the caller into slot `j` of the callee (track P stage P6). The caller
  slot becomes empty. The resource keeps one owner.
* **Moves into a handle.** `Handle{eff, clauses, body, moves}` moves the value in
  slot `moves[j]` of the site into slot `j` of the body, as a call does. So a handled
  body can hold linear values. If a clause returns with no `resume`, it stops the
  abort: the unwinder runs `on abort` for the values of the captured frames, which
  include the body, and the handle site goes on (`src/stop.rs`).
* **Near perform.** A perform of a `once` operation from a `near` block through its
  last capability, whose handler frame is right below the block, and whose clause
  starts with `resume` (`near_at`), is one atomic step (`step_near`): the perform,
  then the `resume` at pc 0 of the clause. No abort and no cancel can come between
  them, as at run time: the clause resumes at once. Such a perform has no
  `step_perform` and no `step_cancel`.
* **Cancel.** At any perform that is not near, the machine can cancel: the captured frames go straight
  to the unwinder and the handle site continues. For a task, the root handler is the
  scheduler, so this unwinds the whole task at its next suspension point.
* **Returned capabilities.** A call or a handle adds the capabilities that the callee
  or body returns to the caller's `env` when the call starts. The caller is suspended
  until the callee returns, so this is the same as adding them at the return.

**Errors.** Every stuck state that is a bug is a named predicate. `error` is their
disjunction.

| Predicate | Meaning |
| --- | --- |
| `err_unhandled` | perform with no capability, no live handler frame, or an undeclared operation (E1) |
| `err_dead_cap` | perform through a capability whose handler is gone (E4) |
| `err_resume_used` | resume or capture of a `once` continuation that is used or dropped (E2) |
| `err_resume_fail` | resume or capture in a clause of a `Fail` operation: the clause has no continuation (W0504). The machine has no step for it |
| `err_no_k` | resume or capture in a frame with no continuation |
| `err_overwrite` | acquire into a slot that holds a linear value |
| `err_use_moved` | consume of an empty slot, or a call that moves an empty slot |
| `err_consumed_twice` | consume of a resource that is not live (E3, E5) |
| `err_leak` | normal return with a live linear value (E3) |
| `err_unwind_dead` | the unwinder finds a resource that is not live (E3, E5) |
| `err_no_on_abort` | the unwinder must abort a value whose type has no `on abort` (E3) |
| `err_dup` | a live linear resource is in two slots of frames that can still run (stack, pending, fresh `once` and all `multi` continuations) (E5). A fresh `once` continuation in two frames is not an error by itself: the copies share its record, and a second use is `err_resume_used` (track P stage L4) |
| `err_malformed` | missing block, callee, body or clause; capability index out of range; a `Goto` with no target |

`progress` proves that a state that is not final and not an error always has a next
state. So no error hides as a missing step.

## The checker (`src/checker.rs`)

The checker gives each pc of a block a state (`SS`). The state holds the effect of
each capability in scope (`env`), the live linear slots with their `on abort` flags
(`lin`), and whether the frame can still resume its continuation (`k`).

The states of a block are an annotation (`ann_ok`, track P stage P7). The state at pc 0
is `entry`. An instruction other than `Goto` gives the state of the next pc with
`post` (equal). A `Goto` flows into each target (`flows`): `env` and `lin` are equal
on each edge (W0601 rejects a difference), `k` at the target is at most the
conjunction of the edges. `check` uses the
annotation `the_anns` (one that keeps the rules, if one exists). A block with no
`Goto` has one annotation, `ss_line`, the states before P7 (`src/line.rs`).

The multi rule uses `k` (track P stage L4). An edge can drop `k`: the continuation
is then dead on that path. A `multi` operation can copy a frame that holds a fresh
`once` continuation, if `k` is false: the copies share the record of the
continuation, and no copy can resume it. A drop of it by one copy aborts its frames
once, and a drop by another copy does nothing. P7 had a second flag `kmay` (the
continuation can be fresh on some path) for the multi rule. With the shared record,
`kmay` is not necessary, and L4 removed it. `k_sync` in `inv_b` says: for a `once`
continuation, `k` implies fresh. `b_mexcl` says: a fresh `once` continuation that a
frame can still resume is in no frame of a `multi` continuation.

| Weft rule | Checker clause in `instr_ok` |
| --- | --- |
| (a) a perform of E is in a `handle E`, or E is in the row | `Perform`: `cap < env.len()`, and the effect declares `op` |
| (a) a call needs the callee's row | `Call`: each passed capability has the effect of the callee's parameter |
| (c) a move into a call ends the value in the caller | `Call`: `moves` has no duplicates, each moved slot is live with the `on abort` flag of the parameter (`lins`), and `post` removes the moved slots. `Handle`: the same rules for `moves` and the linear parameters of the body. A clause has no linear parameters |
| (b) `resume` consumes `k` | `Resume` needs `k`; `post` sets `k = false` for `once` |
| a `resume` passes up only the capabilities that the handled body can use (track P) | `Resume`: the suspension rule uses `resume_ups` (the `rups` indices of the clause, or the whole environment if `rups` is `None`); each index is `< env.len()`. `Handle`: a clause with `rups` needs a quiet body (`quiet_body`: each perform is followed by a return) |
| W0504: a clause of `fail` has no continuation | `Resume` needs a clause whose mode is not `Fail` |
| (b) a closure that takes the continuation moves it (plan stage F16) | `Capture` needs `k` and a clause whose mode is not `Fail`; `post` sets `k = false` for `once`; it is not a suspension point |
| (c) a linear value is consumed on every normal path | `Return` needs `lin` empty; `Acquire` needs an empty slot; `Consume` needs a live slot |
| (c) a value live across an abort needs `on abort` | abort rule (`all_abortable`) at a `once` or `fail` perform, and at each suspension point that passes up a capability of an effect with a `once` or a `fail` operation |
| `multi`: everything live across it is `many` | multi rule (`all_many`: no linear value, no usable `once` or `fail` `k`) at a `multi` perform, and at each suspension point that passes up a capability of an effect with a `multi` operation |
| a value that a local handler spares needs no `on abort` (track P, near capabilities) | `Perform`: no abort rule at a `once` perform through the last capability of a `near` block (`near_cap`). `Handle`: a `near` body needs clauses that start with `resume` (`near_clauses`). `Call`: the callee is not `near`. A clause is not `near`, and `main` is not `near`. The invariant `inv_n` (`src/near.rs`) gives that a `near` frame is right above the handler frame of its last capability |
| (d) a capability cannot escape its handle | `Handle`: each `rets` index of the body is `< env.len()`, so it is not the new capability |

A suspension point passes up capabilities. A call passes its arguments. A handle passes
the whole environment (the body and the clauses can use it). A resume passes the
clause's environment (the resumed frames can use it).

## The theorems

All theorems have the same hypotheses: `check(prog)`, `is_trace(prog, tr)`, and
`tr[0] == init(prog)`. `is_trace` means that each state steps to the next. The
execution can have any length and can stop anywhere. Below, the hypotheses and the
triggers are not repeated; see the source for the exact text.

```rust
// E1 (src/lexical.rs)
pub proof fn e1_effect_safety(prog: Prog, tr: Seq<State>)
    ensures
        forall|i: int| 0 <= i < tr.len() ==> !err_unhandled(prog, tr[i]),
        forall|i: int| 0 <= i < tr.len() ==> !err_malformed(prog, tr[i]),

// E2 (src/safety.rs)
pub proof fn e2_one_shot_safety(prog: Prog, tr: Seq<State>)
    ensures
        forall|i: int| 0 <= i < tr.len() ==> !err_resume_used(prog, tr[i]),
        // no resume in a clause of a `fail` operation (W0504)
        forall|i: int| 0 <= i < tr.len() ==> !err_resume_fail(prog, tr[i]),
        // at most one step resumes a given `once` continuation
        forall|i: int, j: int, kid: KId|
            resumes(prog, tr, i, kid) && resumes(prog, tr, j, kid) && !tr[i].konts[kid].multi ==> i == j,

// E3 (src/safety.rs)
pub proof fn e3_abort_safety(prog: Prog, tr: Seq<State>)
    ensures
        // (1) no linear error
        forall|i: int| 0 <= i < tr.len() ==> !err_leak(prog, tr[i]) && !err_overwrite(prog, tr[i])
            && !err_use_moved(prog, tr[i]) && !err_consumed_twice(prog, tr[i])
            && !err_unwind_dead(tr[i]) && !err_no_on_abort(tr[i]),
        // (2) a finalized resource never changes (it is finalized at most once)
        forall|i: int, j: int, r: ResId|
            0 <= i <= j < tr.len() && tr[i].res.contains_key(r) && tr[i].res[r].st != RState::Live
                ==> tr[j].res.contains_key(r) && tr[j].res[r] == tr[i].res[r],
        // (3) `on abort` runs only from the unwinder, and only for a type that declares it
        forall|i: int, r: ResId|
            0 <= i < tr.len() - 1 && live(tr[i], r) && tr[i + 1].res[r].st == RState::Aborted
                ==> step_unwind_abort(tr[i], tr[i + 1]) && unwinding(tr[i]) && tr[i].res[r].on_abort,
        //     a consume happens only on the normal path
        forall|i: int, r: ResId|
            0 <= i < tr.len() - 1 && live(tr[i], r) && tr[i + 1].res[r].st == RState::Consumed
                ==> step_consume(prog, tr[i], tr[i + 1]) && running(tr[i]),
        //     unwinding starts only at a dropped `once` continuation or at a cancellation
        forall|i: int|
            0 <= i < tr.len() - 1 && !unwinding(tr[i]) && unwinding(tr[i + 1])
                ==> (step_return(prog, tr[i], tr[i + 1]) && holds_fresh(tr[i], tf(tr[i])))
                    || step_cancel(prog, tr[i], tr[i + 1]),
        // (4) no leak: at the end, every resource is consumed or aborted
        forall|i: int, r: ResId|
            0 <= i < tr.len() && final_state(tr[i]) && tr[i].res.contains_key(r)
                ==> tr[i].res[r].st != RState::Live,

// E4 (src/lexical.rs)
pub proof fn e4_lexical_resolution(prog: Prog, tr: Seq<State>)
    ensures
        forall|i: int| 0 <= i < tr.len() ==> !err_dead_cap(prog, tr[i]),
        // the clause that runs is the one that the unique `handle` step `m` bound
        // when it minted the capability, in the environment of that handle site
        forall|i: int|
            0 <= i < tr.len() - 1 && step_perform(prog, tr[i], tr[i + 1]) ==> exists|m: int|
                resolves_to(prog, tr, i, m)
                && forall|m2: int| minted_at(prog, tr, m2, c) ==> m2 == m,   // c: the capability at step i

// E5 (src/safety.rs)
pub proof fn e5_multi_shot_restriction(prog: Prog, tr: Seq<State>)
    ensures
        // every `multi` continuation holds only clean frames
        forall|i: int, k: KId|
            0 <= i < tr.len() && tr[i].konts.contains_key(k) && tr[i].konts[k].multi
                ==> all_clean(prog, tr[i], tr[i].konts[k].frames),
        // so each resume of a `multi` continuation pushes code frames `g` that
        // hold no resource and cannot resume a `once` continuation
        forall|i: int, m: int| /* step i resumes a multi continuation; g is its frame m */
            ==> !nonempty(g.slots)
                && (g.k is Some && !tr[i].konts[g.k->0].multi ==> !ss_of(prog, g).k),
        // no resource has two owners; a fresh `once` continuation that a frame
        // can still resume has one owner, and no `multi` continuation holds it
        forall|i: int| 0 <= i < tr.len()
            ==> b_unique_res(tr[i]) && b_unique_k(prog, tr[i]) && b_mexcl(prog, tr[i]),
        forall|i: int| 0 <= i < tr.len() ==> !err_dup(tr[i]),

// All errors, and progress (src/safety.rs, src/progress.rs)
pub proof fn soundness(prog: Prog, tr: Seq<State>)
    ensures forall|i: int| 0 <= i < tr.len() ==> !error(prog, tr[i]),
pub proof fn progress(prog: Prog, s: State)       // for any state
    requires !final_state(s), !error(prog, s),
    ensures exists|s2: State| step(prog, s, s2),
pub proof fn no_stuck(prog: Prog, tr: Seq<State>)
    ensures forall|i: int| 0 <= i < tr.len() ==> final_state(tr[i]) || exists|s2: State| step(prog, tr[i], s2),
```

`resolves_to(prog, tr, i, m)` says three things. Step `m` is the `handle` that minted the
capability `c` of the perform at step `i`. The new top frame is clause `op` of the
instance that step `m` recorded, in the handle-site environment. The captured
continuation starts at the topmost handler frame of `c`.

## The proof idea

Two invariants hold at every reachable state. Each step keeps them (`lemma_a_step`,
`lemma_b_step`).

**`inv_a`, structure** (`src/scope.rs`, `src/scope_steps.rs`):

* Each frame is well typed: its environment matches the checker's effect list through
  `hinfo`, and a clause frame links to its continuation.
* `based`: each capability that a stack frame can use has its handler frame below that
  frame. This gives E1 and the first part of E4. Rule (d) keeps it at `handle`: without
  rule (d), the handle site holds the new capability, but its handler frame is above it.
* `scoped`: for frames `i < i2`, a capability of frame `i2` is a handler between them,
  or frame `i` passed it up. A perform captures up to the *topmost* handler frame of its
  capability. So every captured frame passed that capability up, and the checker's rule
  at that frame's suspension point applies (`lemma_capture_rules`).
* `below_h`: the frame below a handler frame passes up only the capabilities of that
  handler's clauses. Continuations satisfy the same rules, relative to their clause.

**`inv_b`, ownership** (`src/own.rs`, `src/own_steps.rs`):

* A position is a stack frame, a pending frame, or a frame of a fresh continuation.
  Each live resource is in exactly one slot of one position. A fresh `once`
  continuation that a frame can still resume (`k` in the checker state) is held by
  exactly one position, and by no frame of a `multi` continuation (`b_mexcl`). Other
  holders of a fresh `once` continuation are copies that cannot resume it. A
  continuation inside a continuation has a smaller id.
* The slots of each frame match the checker state. Pending frames and frames of fresh
  `once` continuations hold only values with `on abort` (from the abort rule at
  capture). The frames of a `multi` continuation are clean (from the multi rule at
  capture).
* Each step relabels positions (`lemma_b_corr`, `lemma_b_local`). At a final state no
  stack frame and no pending frame exist. The id order then excludes a fresh `once`
  continuation (`lemma_no_fresh_at_final`), so no resource is live.

## Vacuity guards (`src/examples.rs`)

Each guard is a verified lemma.

| Milestone | Accepted program | Rejected program, and a concrete bad execution | Hypotheses satisfiable |
| --- | --- | --- | --- |
| E1 | `example_ok_checks` | `example_unhandled_rejected`, `example_unhandled_is_error`: a perform with no `handle` reaches `err_unhandled` | `example_hypotheses_satisfiable` |
| E2 | `example_ok_checks` | `example_twice_rejected`, `example_twice_is_error`: a clause resumes twice; 8 states to `err_resume_used` | `example_hypotheses_satisfiable` |
| E3 | `example_ok_checks`, `example_lex_checks` (abort path) | `example_no_abort_rejected`, `example_no_abort_is_error`: a value with no `on abort` is live across a perform whose clause drops the continuation; 5 states to `err_no_on_abort`. `example_leak_rejected`, `example_leak_is_error`: `err_leak` | `example_hypotheses_satisfiable`, `example_lexical` |
| E4 | `example_lex_checks` | `example_escape_rejected`, `example_escape_is_error`: the body returns its own capability; 4 states to `err_dead_cap` | `example_lexical` |
| E5 | `example_multi_ok_checks` | `example_multi_rejected`, `example_multi_is_error`: a linear value is live across a `multi` perform; after the first resume it is duplicated (`err_dup`), and the second resume consumes it again; 9 states to `err_consumed_twice` | `example_multi_ok` |
| E5, dead copy (L4) | `example_dead_copy_checks` (`src/dead_copy.rs`) | `example_dead_copy_resume_rejected`: the twin resumes after the `multi` perform; no annotation has `k` there | `example_dead_copy_trace`: 7 states; after the first resume of `choose`, two frames hold the fresh `once` continuation of `ask` (no error) |
| E2, join (P7) | `example_join_checks` | `example_join_resume_rejected`: a clause resumes on one path, joins, and resumes again; no annotation has `k` at the second resume | none (the E2 trace above) |
| E3, moves (P6) | `example_move_checks` | `example_move_rejected`, `example_move_is_error`: `main` moves `x` into `f`, `f` consumes it, then `main` consumes `x` again; 5 states to `err_use_moved` | `example_move_trace` |
| E2, no continuation (W0504, `src/fail.rs`) | `example_fail_ok_checks`: the body holds a value with `on abort` across a `fail` perform, and the clause returns | `example_fail_resume_rejected`, `example_fail_resume_is_error`: the clause of `fail` resumes; 4 states to `err_resume_fail`, with no `resume` step | `example_fail_hypotheses_satisfiable`: 9 states; the unwinder aborts the value, and the run ends |
| E2, a continuation as a value (F16, `src/capture.rs`) | `example_capture_ok_checks`: the clause captures its continuation and returns | `example_resume_capture_rejected`, `example_resume_capture_is_error`: the clause resumes, then captures; 8 states to `err_resume_used`. `example_capture_resume_rejected`: a `once` continuation does not resume in the frame after a capture | `example_capture_hypotheses_satisfiable`: 10 states; the return drops the captured continuation, the unwinder aborts the value, and the run ends |
| W0302, W0502, W0503: tokens (`src/affine.rs`) | `example_kept_accepted`: a use that keeps the token (`Consume`, `Acquire`) and a move; `example_many_accepted`: a `many` token is dropped before a `multi` perform and acquired again after it | `example_use_after_move_rejected`, `example_use_after_move_is_error`: a use after a move reaches `err_use_moved`. `example_once_across_multi`: a `once` token live across a `multi` perform is rejected and a run reaches `err_consumed_twice` | `affine_safety` is `soundness` for the token encoding |
| E3, a clause stops the abort (`src/stop.rs`) | `example_stop_checks` | `example_stop_no_on_abort_rejected`, `example_stop_no_on_abort_is_error`: the moved value has no `on abort`; the run reaches `err_no_on_abort`. `example_stop_use_after_move_rejected`, `example_stop_use_after_move_is_error`: the site consumes the value after the handle moved it; the run reaches `err_use_moved` | `example_stop_trace`, `example_stop_sound` |

* `example_hypotheses_satisfiable`: a full 10-state execution of the accepted program
  (`handle`, `acquire`, `perform`, `resume`, `consume`, and the returns). It meets
  every hypothesis. All the theorems apply, and the resource ends consumed.
* `example_lexical`: two handlers of the same effect. The inner handler frame is the
  closest one, but the perform goes through the outer capability, so the outer clause
  runs. E4 names step 0 (the outer `handle`) as the step that minted the capability.
  The outer clause then aborts, and the unwinder removes the four captured frames.
* `example_multi_ok`: an accepted program resumes a `multi` continuation twice
  (11 states).
* `example_move_trace`: a full 6-state execution of an accepted program that moves a
  linear value into a call. The callee consumes it, and the run ends.
* `example_stop_trace`: a full 9-state execution. The handle moves a value into its
  body, the body performs, and the clause returns with no `resume`. The unwinder runs
  `on abort` for the value and removes the frames, and the site returns.
  `example_stop_sound` applies the soundness theorem and E1 to E5 to it.
* `example_near_trace` (`src/near_ex.rs`): a full 9-state execution. The handle
  moves a value with no `on abort` into a `near` body, the body performs through its
  own capability (one `step_near`: the clause resumes at once), consumes the value
  and returns. `example_near_checks` accepts the program; `example_far_rejected`
  and `example_near_return_rejected` reject it with a body that is not `near` and
  with a clause that returns with no `resume`. `example_near_sound` applies the
  soundness theorem, E2 and E4 to the trace.
* `example_mx_trace` (`src/mixed.rs`): a full 9-state execution. The effect has
  a `once` and a `multi` operation. The site holds a value with no `on abort`
  across the `handle`. The body performs the `multi` operation, the clause
  returns and drops the `multi` continuation (the handler frame and the body
  only), and the site consumes the value. `example_mx_checks` accepts the
  program; `example_mx_copy_rejected` and `example_mx_call_rejected` reject a
  body that holds a value across the copy (at the perform, and at a call that
  passes up the capability). `example_mx_sound` applies the soundness theorem,
  E4 and E5 to the trace.
* `example_unwind_order`: slot 0 holds the newer value and slot 1 the older one. The
  unwinder takes slot 1 first (`max_slot`).
* `example_join_checks`: a clause branches, resumes on one path only, and joins. The
  checker accepts it with `k` false at the join (P7).
  `example_join_resume_rejected`: a resume after that join is rejected for each
  annotation.

## Mutation tests

Each mutation weakens one checker rule in `src/checker.rs`, or (`order`, `md`, `mu`, `ms4`, `mc3`,
`mf5`, `mf6`, `ks8`, `nr6`, `nr7`, `nr8`, `mx3`) changes a step of the model. Each one makes a soundness lemma or a guard fail. The `*_rejected` guard of that rule also fails, as expected, because the
weak checker accepts the bad program. `cargo xtask verus-mutations effects` runs them: each mutation is a
script `mutations/NAME.py` that changes a copy of the crate in a temporary directory.
The test passes only if Verus gives a result line with at least one error, and that
line is the one in the table below (the `# EXPECT:` line of the script). A failure
with no result, such as no `verus` on `PATH` or a patch that breaks the build, does
not pass. The script shows the functions that fail. It does not change the repository,
and it takes about ten minutes.

```bash
cargo xtask verus-mutations effects        # all mutations
cargo xtask verus-mutations effects call   # one mutation
```

| Name | Mutation | Result | Soundness lemma that fails |
| --- | --- | --- | --- |
| `a` | (a) drop `cap < env.len()` at `Perform` | 260 verified, 2 errors | `lemma_no_struct_error` (E1) |
| `b` | (b) `Resume` keeps a `once` `k` usable | 252 verified, 10 errors | `lemma_b_resume` (E2: `k_sync`), `example_resume_capture_rejected`, `lemma_cl_states`, `lemma_b_near_at`, `example_near_checks`, `example_mx_checks` |
| `c1` | (c) drop the abort rule at a `once` perform | 258 verified, 4 errors | `lemma_capture_rules` (E3), `example_stop_no_on_abort_rejected`, `example_far_rejected` |
| `c2` | (c) `Return` without the empty-`lin` check | 260 verified, 2 errors | `lemma_no_own_error` (E3: `err_leak`) |
| `d` | (d) allow `rets[j] <= env.len()` at `Handle` | 259 verified, 3 errors | `lemma_a_handle` (`based`: E1, E4), `lemma_up_rule` |
| `multi` | drop the multi rule at a `multi` perform | 258 verified, 4 errors | `lemma_capture_rules` (E5), `example_dead_copy_resume_rejected`, `example_mx_copy_rejected` |
| `call` | drop the suspension rule at `Call` | 259 verified, 3 errors | `lemma_up_rule` (E3, E5), `example_borrow_call_rejected`, `example_mx_call_rejected` |
| `resume` | drop the suspension rule at `Resume` | 260 verified, 2 errors | `lemma_up_rule` (E3, E5), `example_rups_none_rejected` |
| `mv1` | (c) `Call` moves a slot that is not live | 261 verified, 1 error | `lemma_no_own_error` (E3: `err_use_moved`) |
| `mv2` | (c) `Call` can move one slot twice | 261 verified, 1 error | `lemma_b_call` (E5: one owner) |
| `mv3` | (c) `Call` moves a value whose `on abort` flag is not the one of the parameter | 261 verified, 1 error | `lemma_b_call` (E3) |
| `mv4` | (c) after `Call`, the moved slots stay live in the caller | 260 verified, 2 errors | `lemma_b_call` (E3), `lemma_mv_states` |
| `mv5` | (c) a handle body can take more linear parameters than the handle moves | 261 verified, 1 error | `lemma_b_handle` (E3) |
| `ms1` | (c) `Handle` moves a value whose `on abort` flag is not the one of the body parameter | 261 verified, 1 error | `lemma_b_handle` (E3) |
| `ms2` | (c) after `Handle`, the moved slots stay live in the site | 257 verified, 5 errors | `lemma_b_handle` (E3), `example_stop_checks`, `example_stop_use_after_move_rejected`, `example_keep_checks`, `example_near_checks` |
| `ms3` | (c) `Handle` can move one slot twice | 261 verified, 1 error | `lemma_b_handle` (E5: one owner) |
| `ms4` | model: the handle copies the moved values into the body and keeps them in the site | 256 verified, 6 errors | `lemma_b_handle`, `lemma_a_handle`, `lemma_stopk_steps_0_4`, `example_stop_use_after_move_is_error`, `example_near_trace`, `lemma_n_step` |
| `order` | model: the unwinder takes the newest value, not the highest slot | 260 verified, 2 errors | `lemma_max_slot_exists`, `example_unwind_order` |
| `j1` | (b) the join keeps `k` that one edge does not have (no conjunction) | 260 verified, 2 errors | `lemma_b_goto` (E2: `k_sync`), `example_join_resume_rejected` |
| `j3` | (c) the join lets `lin` differ on an edge | 261 verified, 1 error | `lemma_b_goto` (E3) |
| `mk` | multi rule without the `k` condition (a copy can resume its `once` continuation) | 260 verified, 2 errors | `lemma_many_dead` (E5), `example_dead_copy_resume_rejected` |
| `md` | model: a return drops only a fresh `once` continuation, not a fresh `multi` one | 259 verified, 3 errors | `lemma_b_return_drop` (E3: the frames of the `multi` continuation can hold a fresh `once` continuation), `lemma_c_return_drop` (`inv_c`), `example_mx_trace` |
| `mu` | model: the unwinder drops only a fresh `once` continuation, not a fresh `multi` one | 261 verified, 1 error | `progress` |
| `mf1` | W0504: drop the no-continuation rule at `Resume` (a clause of `fail` can resume) | 260 verified, 2 errors | `lemma_no_own_error` (E2: `err_resume_fail`), `example_fail_resume_rejected` |
| `mf2` | drop the abort rule at a suspension point that passes up a `fail` operation | 261 verified, 1 error | `lemma_up_rule` (E3) |
| `mf3` | drop the abort rule at a `fail` perform | 261 verified, 1 error | `lemma_capture_rules` (E3) |
| `mf4` | multi rule: the `k` condition counts only a `once` continuation, not a `fail` one | 261 verified, 1 error | `lemma_many_dead` (E5) |
| `mf5` | model: a clause of a `fail` operation has a `resume` step | 261 verified, 1 error | `example_fail_resume_is_error` (the guard only: the checker still rejects the resume, so no soundness lemma needs the missing step) |
| `mf6` | model: a perform of a `fail` operation captures a `multi` continuation | 259 verified, 3 errors | `lemma_b_perform_at`, `lemma_a_perform_at` (`k_link`), `lemma_steps_0_3` |
| `ma1` | (c) drop the rule at `Consume` (a moved token can be used again: W0302, W0502) | 257 verified, 5 errors | `lemma_no_own_error` (E3: `err_use_moved`), `example_use_after_move_rejected`, `example_move_rejected`, `example_stop_use_after_move_rejected`, `example_lin_moved_kept_rejected` |
| `ma2` | (c) drop the rule at `Acquire` (a use that keeps a token acquires it while it is live) | 261 verified, 1 error | `lemma_no_own_error` (E3) |
| `ml1` | (c) the suspension rule at `Call` does not see the live values (a value that a call holds across a `multi` operation of the callee: W0503, third rule) | 259 verified, 3 errors | `lemma_up_rule` (E3, E5), `example_borrow_call_rejected`, `example_mx_call_rejected` |
| `mc1` | (F16) `capture` does not need `k`: a clause can capture a `once` continuation that resumed | 260 verified, 2 errors | `lemma_no_own_error` (E2: `err_resume_used`), `example_resume_capture_rejected` |
| `mc2` | (F16) `capture` keeps a `once` `k`: the clause can resume a continuation that it gave to a value | 260 verified, 2 errors | `example_capture_resume_rejected`, `example_capture_ok_checks` |
| `mc3` | (F16) model: the step of `capture` takes the record from the clause frame, so a return no longer drops it | 258 verified, 4 errors | `progress`, `lemma_b_capture`, `lemma_a_capture`, `example_capture_ok_trace` |
| `rq1` | (track P) drop the quiet-body rule at `Handle`: a clause with `rups` runs under a body that can perform two times | 260 verified, 2 errors | `lemma_a_handle` (`above_h`), `example_rups_twice_rejected` |
| `rq2` | (track P) a quiet body can do anything after a perform (no `quiet_at` after the perform) | 260 verified, 2 errors | `lemma_a_perform_at` (the continuation of a restricted handler is idle), `example_rups_twice_rejected` |
| `rq3` | (track P) `Resume` does not check that each index of `rups` is in the environment | 260 verified, 2 errors | `lemma_a_resume`, `lemma_up_rule` |
| `rq4` | (track P) a `resume` with `rups` passes up no effect to the rules | 261 verified, 1 error | `lemma_up_rule` (E3, E5) |
| `ks1` | (track P, kept slots) a handle drops the rule that a stop capability of the body is one of the site | 261 verified, 1 error | `lemma_a_handle` (`kept_link`) |
| `ks2` | (track P, kept slots) a call drops the rule that a stop capability of the callee is one of the caller | 261 verified, 1 error | `lemma_a_call` (`kept_link`) |
| `ks3` | (track P, kept slots) the handler of a new stop capability can have clauses that are not inert | 261 verified, 1 error | `lemma_a_handle` (`kept_link`) |
| `ks4` | (track P, kept slots) a perform through any capability spares a value in a kept slot | 261 verified, 1 error | `lemma_capture_rules` (E3) |
| `ks5` | (track P, kept slots) a call that passes up any capability spares a value in a kept slot | 261 verified, 1 error | `lemma_up_rule` (E3) |
| `ks6` | (track P, kept slots) a clause can have stop capabilities | 261 verified, 1 error | `lemma_a_handle` (`clause_ok`) |
| `ks7` | (track P, kept slots) at a point that passes up only stop capabilities, any live value needs no `on abort` | 260 verified, 2 errors | `lemma_loose_kept`, `lemma_no_own_error` (E3) |
| `ks8` | (track P, kept slots) model: the unwinder releases a kept value at the handler of any capability of the frame | 260 verified, 2 errors | `lemma_fresh_safe`, `lemma_captured_wait`, `lemma_c_unwind_drop` (`inv_c`) |
| `nr1` | (track P, near capabilities) `Handle` of a near body does not check that its clauses resume first | 260 verified, 2 errors | `lemma_n_step` (`inv_n`), `example_near_return_rejected` |
| `nr2` | (track P, near capabilities) a `call` can call a near block | 261 verified, 1 error | `lemma_n_step` (`inv_n`: a near frame sits right above its handler) |
| `nr3` | (track P, near capabilities) a clause can be a near block | 261 verified, 1 error | `lemma_n_step` (`inv_n`) |
| `nr4` | (track P, near capabilities) each capability of a near block is near, not only the last one | 261 verified, 1 error | `lemma_near_of_cap` (E3) |
| `nr5` | (track P, near capabilities) a clause of a near handler need not start with `resume` | 260 verified, 2 errors | `lemma_near_of_cap` (E3), `example_near_return_rejected` |
| `nr6` | (track P, near capabilities) model: a perform of a `multi` or `fail` operation is near too | 259 verified, 3 errors | `lemma_near_mid`, `lemma_near_shape`, `lemma_b_near_at` (E2, E5) |
| `nr7` | (track P, near capabilities) model: a perform from a near body through a handler further out is near too | 261 verified, 1 error | `lemma_near_shape` |
| `nr8` | (track P, near capabilities) model: a cancel can come at a near perform | 258 verified, 4 errors | `lemma_a_cancel`, `lemma_b_cancel`, `lemma_c_cancel`, `lemma_n_step` |
| `mx1` | (track P, a local copy) the multi rule at a `multi` perform only through a capability whose effect has no `once` operation | 260 verified, 2 errors | `lemma_capture_rules` (E5), `example_mx_copy_rejected` |
| `mx2` | (track P, a local copy) the multi rule at a suspension point only when no passed-up effect has a `once` operation | 260 verified, 2 errors | `lemma_up_rule` (E5), `example_mx_call_rejected` |
| `mx3` | (track P, a local copy) model: a `multi` perform through a capability whose effect has a `once` operation captures a `once` continuation | 259 verified, 3 errors | `lemma_a_perform_at`, `lemma_b_perform_at`, `example_mx_trace` |

L4 removed the rows `j2` and `j4` with `kmay`.

The source in this directory has no mutation. It verifies with 268 verified, 0 errors.

## Rules that the Weft checker must mirror

The proof needs these rules. Some are not obvious from the language description.

1. **The abort and multi rules apply at every suspension point, not only at the
   perform.** A perform captures every frame between it and its handler. So a call that
   passes a capability of an effect with a `once` operation is an abort point for the
   caller: its live linear values need `on abort`. A call that passes a capability of an
   effect with a `multi` operation is a copy point: the caller must hold no linear
   value and no usable `once` continuation. A `handle` passes up the whole environment
   (the body and the clauses can use it). A `resume` passes up the clause's
   environment (the resumed frames can perform through it and capture the clause
   frame). The two "suspension rule" mutations show that these checks are necessary.
   A perform does not capture the frames below its handler frame. So the Weft checker
   applies the rules at an operation of a local handler to the values of its handled
   body only (`spared_at`). If a clause of the handler performs through an outer
   capability, the clause passes the environment up again, and the values outside the
   body count at the operation too.
2. **A usable `once` continuation is a `once` value for the multi rule.** A clause that
   holds a fresh `k` must not perform a `multi` operation through an outer capability,
   and must not call code that can. Otherwise a copy of the clause frame resumes `k`
   again.
3. **A handle body cannot return its own capability** (rule d), also not inside a
   closure. The capabilities that a body returns must come from the handle site.
4. **A perform resolves to the topmost handler frame of its capability.** With `multi`
   continuations, copies of one handler frame can exist. The proof uses "topmost" to
   show that each captured frame passed the capability up.
5. **The unwinder must drop nested continuations.** A dropped continuation can hold a
   clause frame that holds a fresh `once` continuation. The unwinder must drop that one
   too (its frames first), or its linear values leak. The no-leak proof uses the fact
   that an inner continuation is older than the one that holds it.
6. **Clauses run in the handle-site environment.** A clause does not get the new
   capability, and a clause returns no capabilities.
7. **`fail` does not resume.** The model has the mode `Fail`: its clause has no
   continuation, the checker rejects a `resume` in it, and the machine has no step
   for one (`err_resume_fail`). The Weft checker rejects a resume in a clause of
   `Fail.fail`, also in a closure (W0504, ADR 0005). The type pass decides it with
   the verified `weft_verified::eff_embed::rejected_uses`, and `proofs/link`
   (`thm_w0504_hyp`) proves that a program that passes it has no such resume.
8. **`on abort` is atomic.** The model runs `on abort` in one step. The Weft checker
   lets an `on abort` function perform only the standard effects that the root
   handlers serve, not `fail` and not a failure of the runtime, and change only the
   value that it gets. It cannot call a function value that it does not know (W0118,
   ADR 0007). A root handler serves the operation on the task itself: it does not capture
   frames into a handler of the program.
9. **A dead `once` continuation can be copied** (track P stage L4). After a join, a
   `once` continuation that one path did not resume is not usable for a `resume`
   (`k` is the conjunction). The multi rule counts the continuation only while the
   frame can still resume it (`k`). This is the reading of the Weft checker: W0503
   counts it only while it is live (`live_across_multi` with `once_var`). The probe
   `handle Ask { fn ask() { if choose() { 1 } else { 2 } } }` inside a `multi`
   handler of `choose` is accepted (`tests/programs/266_dead_once_copy.wf`,
   `src/dead_copy.rs`). The copies share the record of the continuation, so the
   first drop aborts the body once and a later drop does nothing. P7 counted the
   continuation also when it was dead (`kmay`), and the model gave `err_dup` for
   two holders. L4 closed that difference.
10. **A value of a handle site can go back to the site at a stop** (track P,
   kept slots). A handled body can hold a value of its site in a kept slot
   (`Sig::kept`). A capability is a stop capability (`Sig::stops`) when its
   handler has inert clauses (no `perform`, no `handle`, no `resume`, no call
   that passes a capability): such a clause cannot wait for an abort while it
   holds the continuation of the body. At a suspension point that passes up
   only stop capabilities, a value in a kept slot needs no `on abort`
   (`kept_abortable`): the abort stops at that handler, and the unwinder
   releases the value (`step_unwind_keep`). A stop capability of a handled
   body is one of its site or its own; a stop capability of a callee is one
   of the caller. The Weft checker gives `spared_at` to such a value at a
   call whose aborts each go to a local handler (ADR 0005), and the site
   acquires the value again after the `handle`
   (`weft_sema::factgen::eff_embed`, `Frame::lifts`). `inv_c` (`src/kept.rs`)
   says that each frame that waits for an abort with such a value has the
   handler frame of a stop capability at the base of its sequence.

## Scope and limitations

* **First order.** There are no closure values. A returned closure is modelled by the
  capabilities that it captures (`rets`). Handlers and functions get capabilities
  explicitly.
* **Linear values move only into a call.** A call can move linear values into the
  callee (`moves`). A result, an operation payload and a resume value carry no data.
* **CFG blocks with no data.** `Goto` chooses its target freely. The model has no
  conditions, so each path of the CFG can run.
* **One task.** Cancellation is a nondeterministic abort at any perform, up to the
  handler of that perform. Whole-task cancellation is the case where that handler is
  the root (scheduler) handler. `fail` is an operation of mode `Fail`: its clause has
  no continuation (rule 7 mirrors it).
* **`on abort` is atomic.** It cannot perform or fail (rule 8 mirrors it).
* **Deep handlers only.** A resume puts the handler frame back.
* **Spec checker.** `check` is a Verus spec. `crates/weft-verified/src/eff_embed.rs`
  has an exec check of the same rules on a mirror of the effects fragment, and
  `proofs/link/src/eff_link.rs` proves that it gives `check` of the embedding of the
  mirror (L4). The Weft checker applies the abort rule and the multi rule through the
  suspension facts of sema (`may_abort`, `multi_at`, `clause_multi`, `body_multi`,
  `resumes_at` and `spared_at`) and the spec rules of W0602 and W0503
  (`spec/weft.dl`). No code makes the mirror from those facts yet, so that part is
  not linked to this model.
* **No interaction with group borrowing.** References are not in this model.

## Files

| File | Content |
| --- | --- |
| `src/model.rs` | machine: programs, states, steps, error predicates |
| `src/checker.rs` | static checker |
| `src/line.rs` | straight-line blocks: `ss_line` is their one annotation |
| `src/scope.rs`, `src/scope_steps.rs` | `inv_a` and its preservation |
| `src/lexical.rs` | E1, E4 |
| `src/own.rs`, `src/own_steps.rs` | `inv_b` and its preservation |
| `src/safety.rs` | E2, E3, E5, `soundness` |
| `src/progress.rs` | `progress`, `no_stuck` |
| `src/examples.rs` | vacuity guards |
| `src/dead_copy.rs` | vacuity guards of a dead `once` continuation in a copy (L4) |
| `src/capture.rs` | vacuity guards of `Capture`: a continuation as a value (plan stage F16) |
| `src/affine.rs` | affine values and `once` values as tokens: `affine_safety` and its vacuity guards |
| `src/mixed.rs` | vacuity guards of a local copy: an effect with a `once` and a `multi` operation (track P) |

## Running

```bash
cargo xtask verify-crate effects   # needs `verus` on PATH
```

The pinned Verus revision is in `../VERUS_VERSION`.

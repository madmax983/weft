# Root fix of issue #101 and of the slot order: design

Base: main 565a57e, `/home/user/weft-work/main/bin/weft-main`. Design only: no repo
change, no cargo. The narrow stage (`design.md`) is on hold. Scratch of this design:
`/home/user/weft-work/rcode/root/` (twins), `irscan.py`, `t1-*.txt`, `t1-*.tsv`,
`t2-*.t*`, `own-*.t*` (the measurements), `cls.sh`.

## 1. The exact gap

One `FnFacts` has the component of the function body and one component for each
closure body (`docs/ir.md` 6.1). The components share places and variables. A closure
body has two emits: the facts for its summary (the terms of its interface), and the
instantiated facts for the checks (`factgen::emit_closure`). The instantiated emit
gets a seed: the join of the states of the maker (`ClosureCx::seed`), so a CAPTURE has
the values of the maker there. A PARAMETER has no seed: its entry value is the
interface value (`decls::closure_params`).

Proof that the capture form is whole and the parameter form is not
(`root/tw_*.wf` against `p/e1c.wf`):

- `p/cap1.wf` (`let f = || w.push(3); let g = || { let r = &w[0]; f(); print(r) }`):
  the island of `g` has `mutates_at(n57, w)`, `reads_at(n57, w)`, `uses(f, n57)` at the
  node `f()`. W0301 in the body of `g`. Rejected by both pipelines.
- `p/e1c.wf` (`let g = |x: fn()| { let r = &w[0]; x(); print(r) }; g(|| w.push(3))`):
  the island is n56 -> n57 (`r = &w[0]`, `rebound_at(v11, n57)`) -> n60 (`x()`) -> n64
  (`uses(v11, n64)`). Node n60 has only `may_abort(n60)`. The write of the value is at
  the node of the caller (`mutates_at(n29, w)`, the `Ret` of `g(f)`), and no edge goes
  from n29 into the island.

Each program (the node is the run node of the parameter in the island of the code):

| Program | Main today | Missing or wrong fact |
| --- | --- | --- |
| `p/e1b`, `p/e1c` (direct, no task) | in scope, both pipelines accept, dangling | `mutates_at(n53, w)` (e1b), `mutates_at(n60, w)` (e1c) at `x()` |
| `p/fo12` (`mid(g, f) { g(f) }`) | HOLE (old W0312) | `mutates_at(n57, w)` at `x()`; the write is only at `Main` n21 and `Ret` n26 of `mid(..)` |
| P1 `p/fo11`, `i01_bad` (task in `mid`) | held by R-CODE | the same node in the island; the write is at the slot of `f` |
| P2 `p/b6_t` (`a = Some(&w[0]); x(); match a`) | held by R-CODE | `mutates_at(n9, w)` at `x()`; `uses(a, n10)` is in the island. In the caller the slots are t0 n26..n27 (g), t1 n28..n30 (f) |
| P3 `p/v3` (`\|x, y\| { x(); y(); x() }`) | held by R-CODE | island n8, n9, n10: three run nodes with `may_abort` only; missing `uses(a)`, `rebound_at(a)` at n8 and n10 and `mutates_at(n9, w)` |
| P4 `bat/a12c` (`outer(g, f) { mid(g, f) }`) | held by R-CODE | the same node (n8); and the summary of `outer` has no `via` (`transfer::apply_value` makes `RunOf` with `via: Vec::new()` for a value of the interface, transfer.rs 6198, 6218), so `main` does not know that `x` gets `f` |
| `review/c02_direct_task_bad` (`scope { s => s.spawn(\|\| g(f)) }` in `main`) | fallback (TASK_CODE), the old pipeline accepts, dangling | `mutates_at(n8, w)` at `x()`; the task closure island has the write at n23 |
| `redteam/old3` (the literal inside the task closure), `review/h0c` | in scope, both accept, dangling | the same |
| `root/item_code_rc` (`\|x\| { let r = &w[0]; twice(x); print(r) }`) | in scope, both accept, dangling | the node `twice(x)` in the island: the run of `x` by the item has no value |
| `c10/p/u_c1_kept_reader_ok` (clean) | in scope, A3 fails | `reads_at(n28, k)` at `g()` in the island: the value is a closure of the callee `y` that runs the closure of `main` again |
| `p/n2`, `p/e1e` (clean) | in scope, A3 fails | `reads_at` of `w` at `x()` (n72, n63) |
| B1 `redteam/old1` (`mid(h, f) { scope { spawn(f) }; scope { spawn(h) } }`) | HOLE in scope (old W0312) | no parameter run. `uses(a, n26)` is at the slot of `h` (parameter 0), `mutates_at(n30, w)` at the slot of `f` (parameter 1). The only edge is n29 -> n30. No path n30 -> n26 |
| B1 `redteam/b1a` (the same with `g(h)`) | held by R-CODE | the slot order, and the slot of `h` (n23, n24) has no `uses(a)` at all (seen in `facts`; not traced) |
| `root/made_bad` (`fn mkc(v: &Vec<u64>) -> fn(fn())`, the closure holds `&v[0]` across `x()`) | in scope, both accept, dangling | the island is in the facts of `mkc`, another function: it cannot name `w` of `main` |

Roots: several, not one.

- R1 (issue #101): the run node of a parameter in an instantiated closure body has no
  value. e1b, e1c, fo12, l8, P1, P2, P3, c02, old3, h0c, item_code_rc, and the A3
  failures fo1, fo2, fo9, n2, e1e. P4 and u_c1 are R1 plus a summary that does not say
  what a callee gives to the code (R1b).
- R1m: the code is a closure that a callee made (`made_bad`). Seeds cannot reach it.
- R2 (no issue yet; D3 of the review): the caller puts the task slots of a call in
  the order of the parameters, and the summary has no order of two task runs. B1.
- R3 (#78 item 2, B2 and B3 of the review): a task of a closure of the callee, a
  plain run beside a joined task, a scope inside the task closure. Not #101.
- R4 (#78): W0312 has no `call_mut` for the writes of a slot task. Not #101.

P2 is R1, not R2: with the value at `x()` the island of `g` checks `g` against `f` in
the real order of `g`. The two slots of `g` and `f` in the caller are then enough for
that pair (the task footprints, the references of `main`). They are not enough for
another slot of the same call (B1).

## 2. The fix in the facts (R1): parameter seeds

Rule: the entry value of a parameter of an instantiated closure body is the join of
what each run site of the closure gives it, as the entry value of a capture is the
value of its source in the maker. Then the run node applies each known value "as a
direct run of a known value" (`transfer::apply_value`, the path that `cap1` takes).

The seed of parameter `k` of closure `c` (`Handlers::param_seeds: (ClosureId, u32) ->
AbsVal`, function values and the places of their environments):

- S-direct: a run node whose callee values have `Closure(c)`: the value of argument `k`
  (`apply_value`, the `FnVal::Closure` arm with `Given::Args`). e1b, e1c, c02, old3.
- S-via: a node that applies a summary whose entry of `runs` for a value has
  `Run::via` with `Via { value, arg: k }`, and the values of that code entry have
  `Closure(c)`: the values of the entry (`apply_runs`, where `via_twice` reads the same
  data). fo12, l8, P1, P2, P3.
- S-args: the places that a callee gives to the runs of the code (`Run::args`, today
  `Given::Opaque(places)`): they go into the seed as the environment of a value that
  the node does not know. The run node in the island then has `lends_mut` of them (the
  existing rule of code of a caller, `Applied::lends`).
- S-worst (stage 2): where a summary is not exact for the code (new bit
  `Run::gives_open`: a run node of the callee gives the code a function value that is
  not a `via` entry: a closure of the callee, a result, a deeper callee that lost the
  `via`; also an extern function, an operation of a handler of a caller, a store, a
  result), the seed gets each function value that the same node gives away. `via`
  also composes through a callee (`RunOf::via` in `apply_runs` when the code value is
  a parameter or a capture of the body): P4. u_c1 is S-worst (the value of the callee
  runs the closure itself again).

A closure body can be a run site of another closure, so the seeds need a fixpoint: an
analysis-only pass (`crate::analysis::run`, no facts) over the function body, the
clauses and the closure bodies before the loop `for &cb in &closures`
(`factgen/mod.rs` 1190), until the seeds do not grow.

Where in the code:

- `analysis/clause.rs` (`Handlers`: the field), `analysis/transfer.rs` (`apply_value`,
  `apply_runs`: record the seeds; stage 2: compose `via`).
- `factgen/mod.rs` (`emit_closure`, `ClosureCx`: the seeds; the collect pass; the same
  in the emit of the closure for the views with copies), `factgen/decls.rs`
  (`closure_params`: the entry tree of a parameter joins its seed and keeps
  `FnVal::Param`).
- Stage 2 only: `analysis/summary.rs` (`Run::gives_open`), `sig.rs` (`join_via`),
  `summarize.rs` (`runs_of`).
- `templates.rs`: no change for R1. The apps of the node come from `value_out`.
- No new relation, no rule of `spec/weft.dl`, no W code. The errors are the existing
  W0301, W0302, W0405, W0502 at a line in the closure body (`x : mut(w)`, as
  `f : mut(w)` in `cap1`).

The summary format: the summary of a closure comes from the emit with no seed, so it
does not change in stage 1. Stage 2 adds one bit and more `via` entries (internal
`Summary`). I expect no change of an exported signature (`weft-gate sigdiff`), because
the accesses of the value are already at the node of the maker; the build must show it.

## 3. The blast radius (measured with main)

The model of the new facts is the capture form, which is in scope today. Twins on
main: `tw_e1e`, `tw_e3`, `tw_b6ok` (clean) are accepted; `cap1`, `tw_b6`, `tw_rev`,
`tw_task`, `tw_two` (faulty) are rejected with W0301. The two clean twins that main
rejects in the capture form (`tw_revok`, `tw_twook`) are rejected in the parameter form
today too (`pf_revok`, `pf_twook`: W0301 at the node of the caller). So I found no
clean program that the parameter form accepts and the capture form rejects.

Tier 1 (6478 files; `irscan.py` reads `weft-main ir`):

- 444 files have a closure with a parameter. 86 files (94 closures) have a closure
  body that calls a parameter of function type: these get new facts.
- Of the 86: 15 are in scope, accepted and clean (the risk set: 14 have code with no
  capture and no reference local; `verify/.../fp2.wf` has a `Cap` capture and a value
  that performs). 59 are in scope and rejected today (41 fault, 18 do not): they can get
  more codes (`changed` rows). 12 fall back (11 clean, `i01_bad` faulty).
- 0 of the 86 is a hole in scope. Only 5 files have a reference local in the code
  closure, and none of them is accepted in scope.
- Expected new errors on clean programs in scope: none. Not proved: the build must
  show the 15 files with the same verdict.

Tier 2: a sample of 300 files has 75 with a closure parameter and 0 with the form.
So the form is under about 1% of the tier (under about 570 files); I expect the copies
and mutants of the 86 files.

Scratch and review programs (268, written to attack the form): 219 have the form. In
scope and accepted: 5 faulty (e1b, e1c, fo12, old3, h0c: holes that close) and 7 clean
(`e1e`, `e3`, `n1`, `n2`, `k05_plain_call`, `s05`, `d2_item_form2`: the twins say that
they stay clean).

Stage 2 (S-worst) is the part with a real risk of a false positive: a value that the
callee never gives to the code is in the seed. I could not measure it.

A decision hides here: R1 rejects e1b and e1c, which the old pipeline accepts. They
fault, and the code is the existing W0301 (the gate class `fixed`).

## 4. What becomes dead or narrower

- R-CODE: R1 removes its named cause (P1) and P2, P3; stage 2 removes P4. But R-CODE
  also hides B1 (R2) and B2, B3 (#78 item 2) today. So after R1 it can become a narrow
  frame refusal (S5 and S6 of the review: another task of a function parameter in the
  unit, a closure that holds the scope capability, a plain run of the code or of the
  value, a body inside the task closure). With that, rows 93 and 94, `e03_param_g_ok`,
  `g05_param_code_ref_ok` and `i01_code_ref_across_param_ok` leave the fallback, and
  `i01_bad` is rejected in scope (W0301 in the code). The site walk and the transparent
  code of the narrow design are not necessary. R-CODE is fully dead only after R2 and
  #78 item 2.
- R-VCODE: not reached. Its code of a caller is a clause that gets a capture through a
  perform. A clause parameter at a perform of a local handler has its value already
  (`p/cl1.wf`: W0301 on main). R-VCODE needs a second start of a late slot, or the copy
  of C16. C16 says that c16 does not need R-VCODE lifted, and I agree.
- R-NREF of the parameters (8 files), R-VIFACE and R-VREF (24 files): not reached.
  Their root is R4: the body of an ITEM holds a reference from a parameter while a slot
  task writes. W0312 is `call_mut(P, M, I), call_arg(P, A, J)` at one node, and the
  write of a slot task has no `call_mut` there. That fix is a change of the templates
  (no rule of the spec), but W0312 is coarse: it rejects each clean program that gives
  a writer and a reference into the same place. The `rc` forms (`n04_rc_bad`, `b25`,
  `b26`) are missed by both pipelines and need a rule.
- R1m (`made_bad`) stays open: both pipelines accept it.

## 5. The fact oracle

`c10/p/u_c1_kept_reader_ok` is the same gap: A3 fails at `g()` (n28) in the island of
the closure of `main`, "a callee makes a read of `k`". The value is a closure of `y`
that runs the closure of `main` again, so only S-worst (stage 2) gives the read.
Clean programs in scope fail A3 on main today for R1: `p/n2`, `p/e1e`, and the five of
#101.

A3 needs no new check: it already asks that each access of the callee that the frame
can name is in the facts of the run node. After the fix it must pass on these files,
and the count "summary access(es) not checked" must not grow. Mutation tests
(`RunOptions`, as `no_slot_with`): `no_param_seed` must fail A3 on `n2`, `e1e` and
`fo12`; "direct sites only" must fail on a `via` probe (`fo1`); "no S-worst" must fail
on `u_c1`. One more check is useful: the oracle counts the run nodes of a parameter in
an island whose callee frame had accesses that the frame could not name.

## 6. Stages (each ships alone)

| Stage | Content | Size | Closes | Risk, and what a review must attack |
| --- | --- | --- | --- | --- |
| P1 seeds | S-direct, S-via, S-args; the collect pass; no change of R-CODE or of a summary | M | the holes e1b, e1c, fo12, l8, old3, h0c, item_code_rc; c02 rejected; A3 on n2, e1e, fo1, fo2, fo9 | the fixpoint of the seeds; the views with copies (`instantiate.rs`); a value that performs or starts a task applied in an island (`fp2`); more codes on 59 rejected files; a closure that leaves the node in another way keeps the facts of today |
| P2 flows | `via` through a callee, `Run::gives_open`, S-worst | M | P4 forms, A3 on `u_c1` | false positives of S-worst; the summary fixpoint; sigdiff |
| P3 R-CODE to a frame refusal | `two_runs`: R-CODE only for the frame forms (S5, S6) | S-M | rows 93, 94; e03_ok, g05_ok, i01_ok; i01_bad in scope | each twin of B1 to B3 and of #78 in the `g(f)` form must be rejected or refused; the second node in `mid`; lost-clean entries (old W0312, W0401, W0403, W0405) |
| P4 slot order (R2) | `Run::follows` (the runs that can come before); a back edge between the slots of a call; `uses` at the slot of a `via` value | M | old1 (a hole in scope), B1; a part of S5 | a false positive when the callee has one fixed, safe order; the proof P1 of `with` |
| P5 #78 item 2 | the tasks of a closure of the callee in `task_hows`; `Run::during` with a joined task | M-L | B2, B3; the rest of S5, S6; R-CODE dead | outside this design |

P3 can come before P2 if it keeps the site condition "each use of the function is a
direct call whose code argument is a closure or an item that the node knows" (C1 of
the narrow design, with no transparency rule). Files: P1 `transfer.rs`, `clause.rs`,
`factgen/mod.rs`, `decls.rs`, `weft-interp` (mutation options, `fact_oracle.rs`); P2
adds `summary.rs`, `sig.rs`, `summarize.rs`; P3 `templates.rs`; P4 `templates.rs`,
`nodes.rs`, `frames.rs`, `summary.rs`, `tasks.rs`.

## 7. Decisions of the user

- D1. P1 rejects e1b, e1c and their kind: the old pipeline accepts them, they fault,
  the code is W0301. OK as class `fixed`?
- D2. Where to stop for rows 93 and 94: P1 + P3 (with the site condition), or P1 + P2 +
  P3. Both keep a frame refusal until P4 and P5.
- D3. R2 (`redteam/old1`) is a hole in scope with no issue. A new issue, or #78?
- D4. R1m (`root/made_bad`) and the `rc` forms: both pipelines accept them. A fix
  needs a summary part "the references that the body holds across the run of a value"
  or a coarse rule that rejects clean programs. Open them as issues, or design them?
- D5. R4 (W0312 for the writes of a slot task): it gives back a rule of the old
  pipeline, and it rejects clean programs that main accepts today. This is the price
  of R-NREF, R-VIFACE and R-VREF. Not part of this fix.

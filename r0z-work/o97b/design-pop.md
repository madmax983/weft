# P-OP design: performs and handled per operation

Base: main 565a57e, after W0705X and O97B. Design only. Probes: `o97b/p/s5b_passon_other_ok.wf`,
`s5c_direct_other_ok.wf` and the new ones of section 6.

## 1. The gap

The summaries name an effect, not its operations. `Summary::performs` and `Abort::Perform` hold
`Perform { effect, cap }`. `factgen/handlers.rs` `call_clauses` (752) runs EVERY clause of an
active handler at a call node (`for clause in clauses`), and `frames::reach` gives the handler
for the effect. So:

- s5c (main, a false W0301 today): `rep_other()` performs only `Log.other`, under a handler whose
  `log` clause clears `v`. The call runs the `log` clause too, so `v.clear()` is at the node and
  W0301 fires. The run is clean. Old: W0301 too.
- s5b (after O97B, a false W0301; old W0301): `quiet(rep_other)`, where `quiet` handles only
  `other`. `Run::handled` of `quiet` is empty (its handler passes `log` on), so O97B routes the
  whole effect to the caller's handler, and its `log` clause runs at the node.

Also a precision cost of the same kind everywhere: a callee that performs one operation of a
two-operation effect gets the footprint of every clause.

## 2. The parts

### 2.1 `Perform::ops`

```rust
pub struct Perform {
    pub effect: String,
    pub cap: CapIface,
    /// The operations of the effect that the body can perform through this capability; `None` =
    /// each operation (a stated row, code of a caller, a worst case).
    pub ops: Option<BTreeSet<u32>>,   // indexes of `EffectDecl::ops`
}
```

`Perform` is a key of `BTreeSet<Perform>`; to keep one entry per (effect, cap), move the ops out
of the key: `Summary::performs: BTreeMap<(String, CapIface), Ops>` with
`enum Ops { All, Some(BTreeSet<u32>) }`, join: `All` absorbs, else union. The same for
`Abort::Perform`: `Summary::aborts` keeps the effect-level `Abort` set, and a new
`Summary::abort_ops: BTreeMap<(String, CapIface), Ops>`.

Built:
- at a `Perform` terminator: the one operation of the terminator (`TermKind::Perform { op }`);
- through a callee and a run (`apply::main`, `apply_runs`): the ops of the applied summary;
- `unknown::code_of_caller`, `sig::from_signature`, `from_declaration`, `foreign_fn_parts`,
  `body_worst_case`, `intrinsic`: `All` (a stated row names effects);
- a handler that passes an operation on (`clause::serving_paths`): only the passed operations go
  on, per operation (`clause::serving_path` per op already exists).

### 2.2 `Run::handled` per operation

`Run::handled: BTreeSet<(String, u32)>`. `served_at` reads `serving_path` per operation: an
operation is handled if the local handler around the run has a clause for it or passes it to a
local handler that has one. Intersection per run node as today.

### 2.3 Clause runs per operation

- `frames::reach`: a `Dest::Handler` keeps the ops that reach it (`Dest::Handler { handler,
  value, ops: Ops }`); `served_dests` splits per operation.
- `call_clauses` (handlers.rs 752) and the analysis twin (clause.rs 3556): run only the clauses
  of the ops in the destination (`d.clauses` is a list of (op, clause body), so the filter is
  direct). `ClauseRun` is already per clause body.
- `clause::handler_lands(p, h, op)` already takes an op: the landing edge per op (an abort only
  from a clause that the node can run).
- The activation (O97B 4.4): per (effect, op) of the app, minus `handled`.
- `apply::main`: `escapes_at` stays per effect (the relation of the spec), pushed when an op
  that is not served locally remains; the removal of `call_clauses` (`retain` of the escape)
  only when every op of the node's performs of E is served by an active local handler.

### 2.4 What does not change

- The relations of `spec/weft.dl`, the checker and the bridge: `escapes_at(P, E)` and
  `performs_at(P, C)` stay effect-level; only which clauses run (their footprints) and which
  escapes stay change. No ADR step, no W code.
- `to_effect_sig` (named effects): unchanged, so sigdiff is unchanged.
- W0805, W0702: effect-level (an op that escapes gives the effect).

## 3. Soundness

An op that the node can perform is in `ops` by construction (a perform gives its op; callees
and runs give the union; every unknown case is `All`). A clause runs at the node if its op can be
performed there; a clause whose op cannot be performed there does not run at run time either.
`Run::handled` per op is a must part with the same fixpoint as today. A handler that passes an
op on: the passed op goes to the next handler (per-op `serving_path`), as at run time.

## 4. The fact oracle

A5 checks that a node that runs a clause of a local handler at run time has `performs_at` with
that handler's capability (or the HENV-SHADOW rule). `performs_at` stays per handler, so A5 does
not see which clause the facts run. Add a per-clause check to the clause oracle (A5c): a clause
body that runs at run time from node n must be in the `ClauseRun` set of n (the fact generator
exports the (node, clause) pairs as a non-relation field, as it exports `arg_sites`).
Mutations: on s5c, add the `log` op to the node's ops (an extra clause run: allowed); remove the
`other` op from the node (the `other` clause runs at run time with no clause run at n): A5c must
fail.

## 5. Files and size

`analysis/summary.rs` (`Perform`, `Ops`, `abort_ops`, `Run::handled`), `analysis/sig.rs` (every
constructor, `join_run`, `Inferred::join`, `build`, `from_signature`, `intrinsic`,
`to_effect_sig` reads the keys only), `analysis/summarize.rs`, `analysis/apply.rs` (`main`),
`analysis/transfer.rs` (the code branch, `apply_runs`), `analysis/unknown.rs`,
`analysis/clause.rs` (`serving_paths` per op, `call_clauses`, `note_cap_apps`),
`analysis/callgraph.rs` (`stated`, `summary_of`), `factgen/frames.rs` (`Dest`, `reach`,
`served_dests`, `destinations`), `factgen/handlers.rs` (`call_clauses`),
`factgen/templates.rs`. Docs: `docs/ir.md` 6.7. Size L (every summary constructor and every
reader of `performs` and `aborts`).

## 6. Probes (`tests/gate/probes/fixes/pop/`)

| Probe | Main | After P-OP |
| --- | --- | --- |
| s5c_direct_other_ok (a call that performs only `other`; `log` clause clears) | W0301 (false) | 0 |
| s5c_direct_log_bad (the same, performs `log`) | W0301 | W0301 |
| s5b_passon_other_ok (`quiet` serves only `other`) | 0 on main, W0301 after O97B | 0 |
| s5b_passon_log_bad (`quiet` serves only `other`, value performs `log`) | W0301 after O97B | W0301 |
| both_ops_bad (the value performs `log` and `other`) | W0301 | W0301 |
| forward_op_bad (a callee clause forwards `log` to the outer handler) | W0301 | W0301 |
| multi_two_op_ok/bad (a `multi` op and a plain op of one effect; re-entry only for the `multi` op) | record | the re-entry only where the `multi` op can run |
| task_op (a task that performs one op through a local handler) | W0314 | W0314 |
| stated_row_all (a stated row: every op) | as main | as main |

## 7. What P-OP does not fix

- r09_rec_handled_above_ok: path-insensitive (the base run is reached only by the value of `n`);
  stays a signed lost-clean row.
- U1 (h1_param_norow_calm_ok): an open-row parameter given to a runner; the caller's own facts
  must hold the clause of its handler for each effect (a modular check), as the direct run on
  main does; stays a signed lost-clean row.

Order: right after O97B.

Plan stage R0z Z3b: notes for issue #79 (the join of the facts of a clause over its run nodes).
This text is not posted.

Z3b adds a narrow filter: at the run node of a slot region, the projection of the clause does
not copy a use of the value local, of the environment local, or of a local that only the blocks
of another region of the same slot name (`handlers::slot_drops`). It reads only slot regions
of the C2 copies. Main and the stage give the same verdicts for each program below: each one
is in scope, each one runs clean, and the old pipeline gives 0 errors. The stage does not change
them.

False W0301 of the join on main (`ir`, in scope; old pipeline 0 errors; the run is clean):

| Program | Form | Main (`ir`) |
| --- | --- | --- |
| `z3b/t/cj_late_make_ok.wf` | `f0 = mk(&a[0]); f0(); f1 = mk(&b[0]); f1(); b.clear()` | W0301 of `f1` (no value at the first node) |
| `z3b/t/j3_inner_inval_ok.wf` | a change of `b` in the handled body before the makes | W0301 of `f1` |
| `z3b/t/j1_stale_first_ok.wf` | `f0(); a.clear(); f1()` | W0301 of `f0` at the second node |
| `z3b/t/j2_other_node_ok.wf` | a direct `run(..)` with another closure, a change of its referent, then the run of `f0` | W0301 of `rx` and `f0` |
| `z3b/review/q2_region_local_2loc.wf` | both makes before the first run; the closure body has a local `q` that the inner closure captures | W0301 of `q` |
| `z3b/review/q3_callee_in_closure_2loc.wf` | both makes before the first run; the closure body calls a callee that performs `run` | W0301 of `q` |

The cause: `handlers::copy_part` copies each use of a variable that is not a variable of the
clause from the nodes of the clause to each node that runs the clause. The facts of the clause
come from the join of the parameter values over its nodes, so a node gets the uses of the value
of another node.

B6 (`proofs/link/lints/unbound_use.dl`, the hypothesis `bound_before_use` of
`thm_w0301_no_ub`): `weft lint --rules proofs/link/lints/unbound_use.dl` gives
`use_where_unbound` with the `ir` facts of main for `cj_late_make_ok`, `j2`, `j3`, `q2`, `q3`,
and also for `z3b/review/b6_accept.wf` and `b6_accepted.wf`, which main ACCEPTS in scope (0
errors; 0 lints with the old facts). So the theorem does not cover these accepted programs. It
is no soundness hole (an extra use can only add errors), but it is a gap of the proof cover.
`crates/weft-check/tests/hypotheses.rs` runs the lint only on the corpus, and no corpus program
has the form.

Smallest program (b6_accept, main accepts it, lint fires):

```
effect Run { fn run(g: fn()) }
fn mk(r: &u64) -> fn() / Run { || run(|| print(r)) }
fn main() {
    let a = 1
    let b = 2
    handle Run { fn run(g) { g()
        resume(()) } } in {
        let f0 = mk(&a)
        f0()
        let f1 = mk(&b)
        f1()
    }
}
```

Proposed fix (a stage of its own, with a review of each relation and the tier-2 gate): a
per-node projection. Each node that runs a clause gets only the rows of the variables of its
own arguments (the values of each node in `ClauseRun`, or one emit of the clause for each
node). It must cover the other variable rows too (`overwrites` of a clause that keeps its
parameter: `fixes/r0z3/n1_two_runs_keep`). Then the lint can be a gate check for each program
with copy regions.

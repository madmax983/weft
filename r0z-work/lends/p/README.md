# Stage LENDS: probes and evidence (from stage C10)

The two false positives (main 565a57e and C10 give the same verdict; the program is pending
with `NESTED_TASK_RUN`, and the `ir` facts reject it; each runs clean):

- `n09_ref_param_ok.wf`: `y(n, v: &Vec<u64>, f) / async` reads `v` and gives `f` the closure
  `|| y(n - 1, v, f)`: W0405 (two times) and W0403. The bad twin, `n09_ref_param_bad`
  (`y` pushes to `v`), stays in `tests/gate/probes/fixes/r0zc10/` and must keep its error.
- `n18_method_self.wf` (review program g09 of C10): a recursive method with `self`: W0405 at
  `promoted temporary.n`.

The cause: `sig::build` (and the paths of a stated row) gives a function whose row has an
effect with an operation that takes a reference (`sig::effect_lends`; here `Async`) the part
`lends` = each parameter ("a clause of a caller can change them"). In the recursive self
form the closure that calls `y` applies that summary, so it lends `v` (or the promoted
temporary of `self`), so it is `task_unsafe`. The node `f(..)` makes it a task of the value
slot (and the self call an item slot), and the task writes the lent place (`lends_mut` at
the slot nodes, `task_writes(t, v)`): W0405 against the read at the node, W0403 for the fork
task.

The evidence (run with main):

- `g1.wf`, `g3.wf` (no stated row) and `h1.wf` (n18 with no row): clean.
- `g2.wf` (`/ async`, no read of `v`): W0405 two times and W0403.
- `f1.wf` to `f6.wf` (the same closures with no recursion, also a callee that runs `f`):
  clean in scope.

The two options:

- (a) Drop the effect-row lends where no clause of a user can run (for example a program
  with no `handle`): about 30 to 60 lines in `sig.rs` (`build`, `from_signature`, the
  declared branch of `callgraph::summary_of`) and a flag "no `handle`" to plumb into them.
  It changes the summaries of each function with an `async` (or other reference-taking)
  row in each program with no handler, so it moves many rows of the gate, and it needs a
  soundness review: can a library or another package install a handler around such a call?
- (b) A narrower rule only for the lends that a known closure gets from a callee summary in
  the self form: about 40 lines, but an exception in the worst way of the code of a caller.
  It needs a design review.

Size: M, with a design review first.

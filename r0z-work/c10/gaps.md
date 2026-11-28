# Precision gaps found in stage C10 (issue #79; each needs its own fix stage)

Both are false positives of the `ir` facts of main (565a57e) on a pending program
(`NESTED_TASK_RUN`): the pending rule makes the `ir` errors the verdict, and both
programs run clean. C10 does not change them (its definition side refuses both forms).

1. `tests/gate/probes/fixes/r0zc10/n09_ref_param_ok.wf`: W0405 (2x) and W0403. The worst
   way of the caller's code at `f(..)` writes the reference parameter `v` that `y` only reads.

       fn y(n: u64, v: &Vec<u64>, f: fn(fn())) / async { print(v.len()); if n > 0 { f(|| y(n - 1, v, f)) } }
       fn main() / async { let w = [1]; y(2, &w, |g| g()) }

2. `tests/gate/probes/fixes/r0zc10/n18_method_self.wf` (review program g/g09): W0405 on
   `promoted temporary.n`. The task of the worst way "mutates" the promoted temporary of
   `S { n: self.n - 1 }` that the closure captures.

       struct S { n: u64 }
       impl S { fn y(self, f: fn(fn())) / async { if self.n > 0 { f(|| S { n: self.n - 1 }.y(f)) } } }
       fn main() / async { S { n: 2 }.y(|g| g()) }

## Root cause (found for the C10-FP decision; not built)

One cause for both. `sig::build` (and the stated-row paths) gives a function whose row has an
effect with an operation that takes a reference (`effect_lends`; here `Async`) the part
`lends` = each parameter: "a clause of a caller can change them". In the recursive self
form the closure `|| y(.., v, f)` applies that summary, so it lends `v` (or the promoted
temporary of `self` in n18), so it is `task_unsafe`, so the node `f(..)` makes it a task of
the value slot (and the self call an item slot) whose footprint writes the lent place
(`lends_mut` at the slot nodes, `task_writes(t, v)`): W0405 against the read of `v` at the
node, W0403 for the fork task. Evidence (`weft-work/c10/cmp/fp/`): the same programs with
no stated row are clean (g1, g3, h1); without recursion they are clean (f1 to f6); with
`/ async` and no read at all, still W0405 (g2).

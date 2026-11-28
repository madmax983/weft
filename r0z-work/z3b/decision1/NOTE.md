User decision 1 of plan stage R0z Z3b: the `Vec` rule on a `Vec` of closures

The stage gives W0301 to a clean program whose `Vec` holds a closure with a stale
reference, and that then uses the `Vec` or an element copy. The cause is the `Vec` rule
(docs/ir.md 6.6): the elements of a `Vec` are one place, and the facts give the `Vec` (and
each element copy) the places of each element. Another in-range index value would make the
same program fault. Main accepts each program below through the fallback (the old pipeline
misses the captures of a closure that a callee gives back). The `ir` pipeline of main gives the
same W0301 in scope for the same forms with no handler (`z3b/t/e3_vec_mk.wf`, `e6`), and both
pipelines give it for a `Vec` of references (`e1`, `e5`) and for closures made in place
(`z3b/review/e7_handler_inplace.wf`). These programs are NOT in a tier (decision of the
coordinator).

Each program: `mk(r) = || run(|| print(r))`, `fs.push(mk(&a[0])); fs.push(mk(&b[0]))` in a
handled body of `Run`. Measured with `main2/bin/weft-main` (a52814d) and the stage binary.

| Program | Form | Main | Stage | Run |
| --- | --- | --- | --- | --- |
| `e4_a02_clear_other.wf` | `f0(); a.clear(); let f1 = fs[1]; f1()` (the referent of ANOTHER element changes, then a read) | fallback, 0 errors | W0301 of `fs` at the read | clean: 1 2 |
| `e4b_copy_then_clear_other.wf` | `f0(); let f1 = fs[1]; a.clear(); f1()` (an element copy older than the change) | fallback, 0 errors | W0301 of `f1` at the run | clean: 1 2 |
| `e4d_three_clear_first.wf` | three elements; `f0(); a.clear(); let f2 = fs[2]; f2()` | fallback, 0 errors | W0301 of `fs` | clean: 1 3 |
| `e4e_loop_clear_first.wf` | one run node in a loop; `a.clear()` after the first run | fallback, 0 errors | W0301 of `fs` | clean: 1 2 |
| `e4c_push_after_change.wf` | `fs.push(mk(&a[0])); a.clear(); fs.push(mk(&b[0])); fs[1]()` (a push after the change) | fallback, 0 errors | fallback, 0 errors (R-SLOT-FRESH) | clean: 2 |

So the class with the stage is: after a change of a referent of an element, each later use of
the `Vec` (a read of an element) or of an element copy that was made before the change is
W0301, also if the element that runs does not point there. A change between `Vec.new` and a
push (the form `e4c`, and `fixes/r0z3b/s03_change_before_ok`) is refused (R-SLOT-FRESH), so it
keeps the fallback as main.

A change that a clause or an element makes counts in the same way (it is a change of a
referent). No refusal can keep `e4` in the fallback and still reject row 47
(`a02_vec_same_id_bad`): the two programs differ only in which `Vec` is cleared.

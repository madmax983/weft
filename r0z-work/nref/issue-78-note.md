Stage R0z NREF (the narrow R-NREF of the locals for a known value): the gaps that its review and build found
open on main. None of them is caused by the stage; the stage keeps the nested form of each one in the
fallback (R-NKINNER, R-NKVAL, R-NKUSE). Each one needs its own fix stage.

## Holes in scope on main (0 errors, the program faults in the oracle)

The facts have no check for a callee that runs a function value of an argument as a task and, while the
task runs, uses another argument that reaches the place of the task (#78: the alias rule W0312 does not
see the writes of a task of a callee). For form 1: `rc` places are grouped by type (the decision of the
user); the planned stage RCTYPE maps a place behind `Rc<T>` to the group of `T`, so the write of `evil`
through `c: Rc<R>` and the write of the task through the capture `a` fall in the one group of `R` and
meet in the window of the task. Until then the place of the argument handle is not in the window.

1. Race through an `rc` argument (old W0405; data race in the oracle):
   ```
   struct R { items: Vec<u64>, n: u64 }
   fn evil(f: fn(), c: Rc<R>) { scope { s => s.spawn(f); c.items.push(1) } }
   fn main() {
       let a = Rc.new(R { items: [1], n: 0 })
       let a2 = Rc.clone(&a)
       let h = || a.items.push(2)
       evil(h, Rc.clone(&a2))
   }
   ```
   Variants: `&Rc<R>` (`evilref`), a callee that only reads (`evilr`), a reader task with a writing
   callee, two tasks of the callee (`k2`), and the capture form `let g = || evil(..); g()`.
2. Dangling read through a reference argument (old W0312; `<dangling>` in the oracle):
   ```
   fn par2(f: fn(), v: &Vec<u64>) { let r = &v[0]; scope { s => s.spawn(f); () }; print(r) }
   fn main() {
       let v = [1, 2, 3]
       let h = || v.push(2)
       par2(|| h(), &v)
   }
   ```
   Variants: `par2(h, &v)`, a join before the read (`par2j`), the capture form.
3. The same through a local closure with a reference parameter (old W0312, W0405, W0403):
   ```
   fn main() {
       let v = [1, 2, 3]
       let h = || v.push(2)
       let k = |f: fn(), w: &Vec<u64>| { let r = &w[0]; scope { s => s.spawn(f); () }; print(r) }
       k(h, &v)
   }
   ```

Files: weft-work/nref/review/blocker/x1_*, x2_*, x3_* (direct and capture forms), review/j/d_j01 to
d_j05, d_j09, v_j01 to v_j05, v_j09, review/q/d_q01, d_q02, v_q01, v_q02, review/q2/d_u01, d_u02, d_u04,
v_u01, v_u02, v_u04, review/i/v_i01 (29 HOLE rows of ev.sh with main; the same 29 with the stage).

4. A spawner that holds a loan of its own frame (a local or a capture) across its task of a function
   argument that writes the place (old W0405, W0403; `<dangling>` in the oracle; review round 1 of NREF).
   The loan is not an argument here, unlike forms 1 to 3:
   ```
   fn main() {
       let v = [1, 2, 3]
       let h = || v.push(2)
       let k = |f: fn()| { let r = &v[0]; scope { s => s.spawn(f); () }; print(r) }
       k(h)
   }
   ```
   Variants: the loan in a capture of k (`let r = &v[0]; let k = |f: fn()| { ..; print(r) }`), k made by an
   item (`fn mkk(v: &Vec<u64>) -> fn(fn())`), k gives f to a spawning item (`par7(f, 1)`), and the capture
   form `let g = || { ..k(h).. }; g()`. Files: weft-work/nref/rev1/red/c01d_kcap_gref_bad, c02d_kmade_bad,
   c08_capform_bad, rev1/p/v08_kcap_ref_direct_bad, v17_direct_bad, v20_capture_form_bad. The nested forms
   are refused by R-NKINNER (every call of a function value that can run a task argument).
5. Both pipelines miss (in the fallback on main and with NREF, so a hole of the old pipeline too): a local
   closure that holds a loan and runs, as plain code, an argument that spawns the known writer:
   `apply(|| { let k = |f: fn()| { let r = &v[0]; f(); print(r) }; k(|| { scope { s => s.spawn(h) }; () }) })`
   with `h = || v.push(2)` (rev1/p/v10_kplain_bad; dangling).

## False positives on main (no fault)

4. The order of a slot: the code of the closure g is at `Ret`, after the late slot nodes. A loan that g
   (or a closure that g runs) uses only before its task is used after the changes of the task: false
   W0301 of the `ir` pipeline (by the pending rule on main, so the user sees it):
   ```
   fn apply(f: fn()) { f() }
   fn main() {
       let v = [1, 2, 3]
       let r = &v[0]
       let k = || print(r)
       let h = || v.push(2)
       apply(|| { k(); scope { s => s.spawn(h) }; () })
   }
   ```
   Also review/n_fp3 (an `rc` loan, W0312), review/d/n_d02ok, and the item-slot form review/a_both2_ok:
   `fn both2(f: fn(), g: fn()) { g(); scope { s => s.spawn(f) } }`, `both2(|| v.push(2), || print(r))`.
5. The capture form: g changes the place after its scope while the task holds a loan:
   `let r = &v[0]; let h = || print(r); let g = || { scope { s => s.spawn(h) }; v.push(1) }; g()`:
   false W0301 in scope (review/v_t04, v_t05, v_t07, v_t09, v_t11; n_t07 is the `rc` form, W0312).
6. Both pipelines: a reference from an effect operation (`peek()` resumes with `&w[0]`, a place of the
   caller) is taken as a reference into each place, W0301 (weft-work/nref/k/n_k24_peek_ref_bad).
   And a value that always fails before the use (`h = || { v.push(2); fail("x") }`, `print(r)` after the
   call is not reached): W0301 (k/n_k31_fail_unwind_bad; the rule of run-time values can call it correct).

7. `rc` places are grouped by type: a fresh `rc` object of the same type in g or in h gives W0301 or
   W0405 against a loan of main into another object (both pipelines; rev1/red/e06_g_fresh_rc_ok,
   e07_h_fresh_rc_ok, e08_g_reads_b_rc_type_ok). A precision gap (#79, #91); the planned stage RCTYPE.

## What the stage makes easier to reach

A program with a nested slot of a known value that the stage now gives full facts, and with one of the
forms 1 to 3 in another function or another statement, leaves the fallback and loses the old W0405 or
W0312 of that form. Before the stage such a program stayed in the fallback by R-NREF of the locals.

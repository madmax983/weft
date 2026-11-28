Note for issue #79 (from plan stage R0z Z6 Part C; not posted)

A false W0312 of the `ir` pipeline of main, in scope (found by the design of Z6C, checked
again on main a52814d and with C16 2a5fce0). It is not a part of Z6C: the program never
reaches the copies of the callees, so the stage does not change it. It is a gap that this
work must close. It is not issue #91 (form-a rows of a `multi` operation) and not the
clause join of #79 itself; the coordinator can open its own issue for it.

Smallest program (`weft-work/z6c/found/c08_callee_makes_ok.wf`):

```
effect Run { fn run(g: fn()) }
struct Bx { f: fn() / Run }
fn mk_box() -> Bx { Bx { f: || print(1) } }
fn noop() {}
fn put_default(b: &Bx) / mut(b), Run { b.f = || run(noop) }
fn outer() {
    let v = Vec.new()
    v.push(1)
    handle Run { fn run(g) { g()
        resume(()) } } in {
        let b = mk_box()
        put_default(&b)
        let r = &v[0]
        handle Run { fn run(g) { print(9)
            resume(()) } } in {
            let c = b.f
            c()
        }
        print(r)
    }
}
fn main() { outer() }
```

- Main: in scope (`check --reasons`: no reason), 1 error: W0312 at `put_default(&b)` (line
  13), "`put_default` mutates `b..` while another argument points into `b`". The cause:
  `alias_conflict(call_mut(put_default, b.., 1000000), call_arg(b, 0))`, the store of the
  closure that the callee makes against its own reference argument.
- The old pipeline: 0 errors. The run (`--unchecked --oracle`): clean on both engines (prints 1).
- So it is an FP-IR in scope on main.
- The bad twin (`found/c08_callee_makes_bad.wf`, the clause of H clears `v`): main gives
  W0301 in scope (correct), the old pipeline gives 0 errors and the run faults (an
  `oldmiss`: the `ir` pipeline is right).
- The same family: `weft-work/z6c/review/m1_made_captures.wf` (in scope on main, a false
  W0301; the old pipeline accepts it; the run is clean).
- Z6C does not change either program (both are in scope on main, so the main-first view
  keeps the result of main).

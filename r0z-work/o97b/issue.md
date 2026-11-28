Title: ir facts: the row of a function value that a callee runs has no destination (lost W0301 in scope)

## Summary

A call in the handled body of a local handler of effect `E` can give a function item to a
callee. The callee runs the item. The item performs `E`. At run time the clause of the local
handler runs. The `ir` facts do not show this. They send `E` past the function
(`escapes_at` at the `Ret` node of the call), and no clause of the local handler runs at the
node. So the checker misses a change that the clause makes. The program is in scope: the
`ir` pipeline decides, and it gives 0 errors. The old pipeline gives W0301. The run reads a
freed cell.

Main: 565a57e.

## The smallest program

```weft
effect Tick { fn tick() }
fn work(n: u64) { tick() }
fn outer() {
    let v = Vec.new()
    v.push(1)
    handle Tick { fn tick() {
            v.clear()
            resume(())
        } } in {
        let r = &v[0]
        apply(work, 1)
        print(r + 0)
    }
}
fn main() { handle Tick { fn tick() { resume(()) } } in { outer() } }
fn apply(f: fn(u64), n: u64) { f(n) }
```

- `weft check FILE`: 0 errors. `weft check --reasons FILE`: no reason (in scope).
- `weft check --facts=old FILE`: W0301 at line 12 (`apply : mut(v), the footprint of the
  handler that it performs through`).
- `weft run --unchecked --oracle FILE`: "a read of a freed cell (a dangling reference)", with
  `--engine=ir` and `--engine=ast`.
- `weft run --unchecked --fact-oracle FILE` on the clean twin (the clause reads `v.len()` in
  place of `v.clear()`): A5 fails at the `Ret` node of `apply`: "a clause of the local handler
  of `main.Tick` runs from the node, and the node has `escapes_at` of `main.Tick` and no
  `performs_at` with the capability of the handler".

The facts of `outer` (`weft facts FILE outer`) at the call:

```
escapes_at(n35, "main.Tick").
may_abort(n34).
handler(h0, "main.Tick").
```

There is no `performs_at(n34, c0)` and no clause footprint (`mutates_at(n34, p0)`). The direct
form `work(1)` has `performs_at(n26, c0)` and W0301. The closure form
`apply(|n| work(n), 1)` has `performs_at(n34, c0)` and W0301.

## More forms with the same hole (all in scope, 0 errors, the run faults)

- A callee value: `let a = apply` then `a(work, 1)`.
- A parameter with a row, given on: `fn outer(g: fn(u64) / Tick) { ... apply(g, 1) ... }`.
- A two-level helper, a generic helper, a method, a loop, two runs, a run on one path, a run
  in a `scope` of the callee, a recursive function.
- An operation that returns a value; a `multi` operation.
- `with_timeout(10.ms, report)` with an item as the block.
- A function value in a struct field, an enum payload, an `Option`, a `Vec`, a field of a
  field, a field through `&S` or `Rc<S>`, given to a callee that runs it (see the separate
  record of the struct-field form).

A parameter with no row is a variant with a different face:

```weft
effect Tick { fn tick() }
fn work(n: u64) { tick() }
fn outer(g: fn(u64)) {
    let v = Vec.new()
    v.push(1)
    handle Tick { fn tick() {
            v.clear()
            resume(())
        } } in {
        let r = &v[0]
        apply(g, 1)
        print(r + 0)
    }
}
fn main() { handle Tick { fn tick() { resume(()) } } in { outer(work) } }
fn apply(f: fn(u64), n: u64) { f(n) }
```

The `ir` pipeline gives a false W0805 in `main` and no W0301 in `outer`. The old pipeline
gives 0 errors. The run faults.

## False positives of the same cause

If the local handler is in `main`, the escape becomes a false W0805:

```weft
effect Tick { fn tick() }
fn work(n: u64) { tick() }
fn main() {
    let v = Vec.new()
    v.push(1)
    handle Tick { fn tick() {
            let z = v.len()
            resume(())
        } } in {
        let r = &v[0]
        apply(work, 1)
        print(r + 0)
    }
}
fn apply(f: fn(u64), n: u64) { f(n) }
```

`ir`: W0805 ("`main` performs `Tick`, and no handler handles it"). Old: 0 errors. The run is
clean. With a stated row on the function that holds the handler, the escape is a false W0702.

## The mechanism

1. `analysis/transfer.rs` `apply_runs`: the summary of `apply` runs its parameter 0. The
   analysis knows the value (`work`) and applies its summary at the call (`RunKind::Run`).
2. `analysis/apply.rs` `main`: a perform of the summary through the row
   (`CapIface::Row`) gives `escapes_at` at the node.
3. `factgen/frames.rs` `reach`, arm `Callee::Fn`: a callee that runs a value gets
   `Dest::Past`, the `Fail` handler and the aborts of its own summary. The summary of `apply`
   has no perform of `Tick` (its parameter type has no row, so the effects pass through).
   So there is no local handler as a destination for the row of the value. The arm
   `Callee::Value` reads only the row of the callee value (`value_effects`), not the row of
   an argument that the callee runs.
4. `analysis/clause.rs` `note_cap_apps` makes a handler active only if a closure captures its
   capability, or for the local `Fail` handler. So `run_handlers` is empty, and
   `factgen/handlers.rs` `call_clauses` adds no `performs_at` and no clause run.

## The precision side

A fix that sends the row of each run value to the local handlers of the call must not do so
if the callee handles the effect itself around the run:

```weft
effect Log { fn log(m: i64) }
fn report() { log(1) }
fn quiet(f: fn()) { handle Log { fn log(m) { resume(()) } } in { f() } }
fn outer() {
    let v = Vec.new()
    v.push(1)
    handle Log { fn log(m) { v.clear(); resume(()) } } in {
        let r = &v[0]
        quiet(report)
        print(r + 0)
    }
}
fn main() { handle Log { fn log(m) { resume(()) } } in { outer() } }
```

Main accepts it, and the run is clean. The old pipeline gives a false W0301. So the summary
needs a part for each run of a value: the effects that a local handler of the callee serves
around the run (the part that issue #48 asks for).

## More forms of the same root (found in the design review)

All are in scope on main, get 0 errors, and fault at run time:

- The callee gives the value on to code of a caller (a runner): `quiet(f, runner) { handle Log
  in { runner(f) } }` with a runner closure that a callee made, or an item runner
  `give(work, runit)`.
- A result run of an item maker: `rr(mk)` with `fn mk() -> fn(u64) { work }` and
  `fn rr(m: fn() -> fn(u64)) { let g = m(); g(1) }`.
- A closure that a callee made: `let c = mk()` under the handler, then `quiet(c)` or
  `apply(c)`; or a closure that the maker makes inside the runner (`mk` gives `|n| work(n)`).
- A false stated row: `struct S { f: fn(u64) / Aux }` with `S { f: work }`, where `work`
  performs `Tick`. Both pipelines accept it, also the direct run `let g = s.f; g(1)`. W0705
  checks only a direct function argument.

## The plan (two stages, in this order)

1. Stage W0705X, a rule change in both pipelines (a decision of the user). The row of a
   function type is a promise about what the value performs through its row. W0705 checks it
   at every place whose type is declared and gets a function value, at every depth: a
   parameter (also inside a tuple, an `Option`, a `Vec`, a struct or an enum), a result, a
   field, a payload, an operation argument and a resume value. A perform through a captured
   capability does not count. A parameter with no row that goes into such a place gets a bound
   from the runs of its value, and a caller that gives a value outside the bound gets W0705.
   This closes the false-row forms. A clean program with a false row that never hurts is
   rejected too: that is the cost of the rule.
2. Stage O97B, facts only, after W0705X:
   - Part 1, precision: the summary part `Run::handled`. An escape of an item app or a parameter
     app goes away only where a handler of the callee serves the effect around each run. A
     closure app, a value from an rc object and a task run keep their escapes. A closure that a
     call made outside a handler (by a must scan) does not go to that handler. This removes false
     W0805 and W0702, and a false W0301 of such a closure.
   - Part 2, the destinations: the local handlers of the call are the destinations of the row of
     each value that the analysis knows at the node (also through a field, a result, a runner,
     a callee value, an rc object, a closure that a callee made, a write through a borrow, a
     callee or a clause). The analysis makes the handler active when the applied summary performs
     the effect through the row, and runs again with the new edges. This closes the lost W0301 of
     each form above.

Two false W0301 remain, and the old pipeline gives them too: a callee handler that serves only
another operation of the effect (a follow-up stage P-OP: performs and handled per operation
fixes it, and the same false W0301 of a direct call on main), and a recursive callee whose base
run is reached only through its handler by the value of an argument.

---
_Generated by [Claude Code](https://claude.ai/code)_

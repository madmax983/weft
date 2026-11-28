Title: A function value in a struct field (or another aggregate) that a callee runs: both pipelines miss the clause of a local handler

## Summary

A function item can go into a struct field, an enum payload, an `Option`, a `Vec` or a field
of a field. A callee gets the aggregate and runs the function value. The value performs an
effect `E`. A local handler of `E` around the call runs its clause at run time. Both
pipelines accept the program, and the run reads a freed cell. This record goes with the
cause-B issue (the row of a function value that a callee runs has no destination). Stage
O97B fixes the `ir` pipeline for these forms.

Main: 565a57e.

## The smallest programs

A struct given to a callee that runs the field:

```weft
struct S { f: fn(u64) }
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
        let s = S { f: work }
        runs(s)
        print(r + 0)
    }
}
fn main() { handle Tick { fn tick() { resume(()) } } in { outer() } }
fn runs(s: S) { let g = s.f
    g(1) }
```

A field given to a callee that runs it:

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
        let s = S { f: work }
        apply(s.f, 1)
        print(r + 0)
    }
}
fn main() { handle Tick { fn tick() { resume(()) } } in { outer() } }
struct S { f: fn(u64) }
fn apply(f: fn(u64), n: u64) { f(n) }
```

For both:

- `weft check FILE`: 0 errors, `--reasons`: no reason (in scope).
- `weft check --facts=old FILE`: 0 errors.
- `weft run --unchecked --oracle FILE`: "a read of a freed cell (a dangling reference)".
- The clean twin (the clause reads `v.len()`) fails the fact oracle: A5.

## The forms (main, in scope unless stated)

| Form | `ir` | old | run |
| --- | --- | --- | --- |
| struct field, the callee runs it | 0 | 0 | fault |
| `apply(s.f, 1)` | 0 | 0 | fault |
| enum payload, `Option`, `Vec` element | 0 | 0 | fault |
| field of a field, field through `&S`, field through `Rc<S>` | 0 | 0 | fault |
| field written after the make (`s.f = work`) | 0 | 0 | fault |
| struct that a callee returns, given to a runner | 0 | 0 | fault |
| a method that runs `self.f` | 0 | 0 | fault |
| tuple `(work, 1)` given to a runner | fallback (group C) | 0 | fault |
| `let g = s.f; g(1)` in the handled body itself | W0301 | 0 | rejected |
| the same with a struct that a callee returns | W0301 | 0 | rejected |
| the callee handles `Tick` around the run | 0 | 0 | clean |

## The mechanism

In the `ir` pipeline this is the same root as cause B. The facts of `outer` have
`escapes_at(n37, "main.Tick")` at the `Ret` node of the runner call, `handler(h0,
"main.Tick")`, and no `performs_at`. The escape exists because the analysis follows the item
into the field and applies its summary at the call. But no local handler is a destination of
the row of that value (`factgen/frames.rs` `reach`), and `analysis/clause.rs`
`note_cap_apps` does not make the handler active. A direct run in the handled body
(`let g = s.f; g(1)`) has `performs_at` and W0301, so the field is followed.

The old pipeline follows only a function item that is a whole argument. It does not see an
item inside an aggregate, so it misses every form above, also the direct run. This matters
only for a program in the fallback, for example the tuple form.

## A false stated row in a field

A field type can state a row that the stored value does not keep:

```weft
effect Tick { fn tick() }
effect Aux { fn aux() }
fn work(n: u64) { tick() }
struct S { f: fn(u64) / Aux }
fn runs(s: S) / Aux { let g = s.f
    g(1) }
```

`S { f: work }`, given to `runs` under a local handler of `Tick` whose clause clears a vector:
both pipelines accept it, also the direct run `let g = s.f; g(1)`, and the run reads a freed
cell. W0705 checks only a direct function argument. The facts trust the row `Aux`, so `Tick`
goes to no handler.

## The fix

1. Stage W0705X (a rule change in both pipelines, a decision of the user): W0705 at every
   declared place that gets a function value, at every depth (a parameter, also inside a tuple,
   an `Option`, a `Vec`, a struct or an enum; a result; a field; a payload; an operation argument;
   a resume value). It counts the performs through the row of the value. A parameter with no row
   that goes into such a place gets a bound from the runs of its value. This closes the
   false-row forms. The `ir` types a value by its true row, so the check compares the declared
   type of the place with the type of the value, position by position.
2. Stage O97B part 1: the summary part `Run::handled`, so that a callee that handles the effect
   itself stays accepted.
3. Stage O97B part 2: the destinations. The values that the analysis knows at the call (through
   aggregates, copies, items, results, borrows, callees, clauses and rc objects) give the local
   handlers of the call as destinations, and the analysis makes the handler active when an
   applied run summary performs the effect through the row. This closes each form of the table
   in the `ir` pipeline.

The old lowering gets the W0705X flows that it can see. The tuple form stays in the fallback,
held by the group-C refusal of stage F18 (a value aggregate that code of a caller can run on
another thread). A new stage F18T lifts that refusal for a value aggregate that the callee only
runs as plain code.

---
_Generated by [Claude Code](https://claude.ai/code)_

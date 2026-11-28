TITLE

Interpreter (both engines): a closure in a kept cell of a frame that ended keeps its captures of the frame before the copy at a `multi` resume

BODY

## Problem

At a `multi` resume the machine copies the frames of the continuation (`copy_frames`,
`crates/weft-interp/src/machine/effects.rs`). It copies the cells that the copied frames
own: slots, temporaries, `Vec` and `Box` buffers, and (from the fix of issue #94) the
capture cells of the closure values that they reach.

It does not copy a **kept cell that no copied frame owns**: the cell of a local or of a
parameter of a frame that ended, which a closure still holds as a kept capture
(`docs/ir.md` 5.1.7: "A `Kept` cell stays readable for the closure after the end of the
variable"). The copies of the frame share that cell and the value in it. If the value is
a closure, the machine does not walk it, so its own captures are not mapped:

- its reference (`ByRef`) still points into the frame before the copy;
- its continuation (`Kont`) is still the record of the frame before the copy.

A copy then reads and writes the frame before the copy. A write changes the state from
which the next resume starts. This is not the copy of the handled body that ADR 0005 and
`docs/plan/core-ir-inputs/semantics.md` 8.4 state ("closures that point into a copied
cell point into the copy").

The AST engine and the IR engine give the same result here, before and after the fix of
#94, so the engine differential does not see the form. The fix of #94 made the IR engine
equal to the AST engine; it did not change this form (found by the design review of the
fix of #94, "form D").

## Reproduction (main 565a57e, and after the fix of #94; `weft run --unchecked --oracle`)

`k9`: a local of a block that ended. In scope, 0 errors with the `ir` pipeline (the old
pipeline gives one W0301). Both engines print `1` `2`. The direct form (`let f = ..` with
no block and no `g`) prints `1` `1`.

```
effect C { multi fn c() -> bool }
fn main() {
    handle C { fn c() { resume(true); resume(false) } } in {
        let n: Vec<u64> = Vec.new()
        let g = {
            let f = || { n.push(1); n.len() }
            || f() + 0
        }
        let b = c()
        print(g())
    }
}
```

`k4`: a parameter of a callee that returned. In scope, 0 errors with both pipelines.
Both engines print `1` `2`.

```
effect C { multi fn c() -> bool }
fn mk(f: fn() -> usize) -> fn() -> usize { || f() + 0 }
fn main() {
    handle C { fn c() { resume(true); resume(false) } } in {
        let n: Vec<u64> = Vec.new()
        let f = || { n.push(1); n.len() }
        let g = mk(f)
        let b = c()
        print(g())
    }
}
```

`k2`: the same with a read only (`let f = || n.len()`, and `n.push(1)` after `c()`).
In scope, 0 errors. Both engines print `0` `0`; the copy semantics gives `1` `1`.

`k7`: the continuation form. The checker accepts it (0 errors; it is in the fallback,
stage F16). Both engines print `[1]` `[1, 5]` `[1, 5, 10]`. The same program with no
`wrap` (`e01` of #94) prints `[1]` `[5]` `[5, 10]`: each copy of the clause frame must
resume its own copy of the continuation of `pick`.

```
effect Choice { multi fn choose() -> bool }
effect Pick { multi fn pick() -> u64 }
fn wrap(f: fn(u64) -> ()) -> fn(u64) -> () { |x: u64| f(x) }
fn run() -> u64 / Choice {
    let acc: Vec<u64> = Vec.new()
    handle Pick {
        fn pick() {
            let k = |x: u64| resume(x)
            let g = wrap(k)
            let b = choose()
            if b { g(1) } else { g(5); g(10) }
        }
    } in {
        acc.push(pick())
        print(acc)
    }
    0
}
fn main() {
    handle Choice { fn choose() { resume(true); resume(false) } } in { let r = run() }
}
```

The plain-data relative: a counter closure (`fn mk() -> fn() -> u64 { let count = 0;
|| { count += 1; count } }`, `let f = mk(); let b = c(); print(f())`) prints `1` `2` on
both engines: the copies share the kept cell of `count`.

A variant with a memory fault is rejected by both pipelines (W0301), so I have no
accepted program that faults: in `k9` put `Vec<&E>` for `n`, `|r: &E| n.push(r)` for `f`,
and read `n[0].hp` in the second run. The second copy then reads a reference into the
first copy, which ended. Both engines fault ("a reference into a local whose scope ended
is used").

## Where the programs are

- `crates/weft-interp/tests/multi_captures/k9_kept_block_local_pin.wf`,
  `k4_kept_wrapper_writes_pin.wf`, `k2_kept_closure_in_closure_pin.wf`,
  `k7_kont_in_kept_pin.wf`.
- The test `a_closure_in_a_kept_cell_that_no_copied_frame_owns_keeps_its_capture_cells`
  (`crates/weft-interp/tests/compile_ir.rs`) pins the output of today on both engines. A
  fix must change the test.
- `docs/plan/core-ir.md`, "I94 as built"; `docs/ir.md` 8.1.

## Consequences

- The fact oracle runs the IR engine. The facts model the copy of each local of the
  handled body (`rebound_at` at the `Copy` node). For these programs the run does not do
  what the facts say, and the oracle does not see it (the frames of a copy are not
  followed).
- Plan stage R0z Z4 Part C: a continuation closure that reaches the copied clause frame
  only through a kept cell (`k7`) still resumes the record of the frame before the copy.
  With the fact oracle, the check "fact oracle (kont region)" would fail if such a
  program came into scope. Z4 Part C must keep this form in the fallback, with a probe.

## Options (a decision of the user)

1. Copy such cells on both engines: at a `multi` resume, walk the kept cells of each
   closure value that the copied frames reach, and copy a kept cell that no live frame
   owns, with the closure values in it. This also changes the counter closure (`1` `1`
   in place of `1` `2`) and the text of semantics.md 8.4. The machine has no record
   today of "no frame owns this cell".
2. Reject such a value across a `multi` operation in the checker, as ADR 0005 does for a
   function value in an `Rc` (W0503). This rejects programs that both pipelines accept
   today, so it is a new language rule.
3. Keep it as the stated semantics: a kept cell of a frame that ended is state of the
   closure that the copies share, as the cell of a moved capture is. Then ADR 0005 and
   the facts (`rebound_at`) must say so, and the facts must not bind such a closure
   again at the `Copy` node.

## Expected

A decision, then one of the options. In each case the two engines stay equal, and the
pins of the test change with the decision.

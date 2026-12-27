# ADR 0029: Parallel loops (`par for`)

Status: proposed. Date: 2026-12-26.

This is a design only. Nothing is built.

What Mark asked for (2026-12-26): "tasks should take partitions, having some sort of
fanout par_iter primitive would be a huge dx win". It takes a set of work and partitions it
"across as many parallel tasks as I am allowed". It "covers both fanout on cpu and gpu", and
it ends with a join. The form of it below is a proposal.

## Context

`fork` runs two branches. `scope` starts any number of tasks, but in a loop over one buffer
the tasks cannot write. We ran these on today's checker:

| Program | Result |
| --- | --- |
| `for c in v[] { s.spawn(\|\| print(c.x)) }` | accepted |
| `for c in v[] { s.spawn(\|\| { c.x = 1 }) }` | W0405. Each element is the one place `v[]`, so two tasks seem to write the same memory. |
| A loop cuts a part off the front of the rest and spawns a task for it. | W0405 and W0301 |
| A function splits a slice in two and calls itself in both branches of a `fork`. | accepted, but we had to declare the split of a slice ourselves: only `Vec` has `split_mut` |
| The same function with the work as a parameter, `f: fn(&[u64])` | W0405. The body runs `f` two times at one time, and it does not know that the parts differ. |

So a user must write the recursion again for each kernel, and a library cannot offer it.

## Decision

### 1. The loop

```weft
// Proposed syntax.
par for e in world.entities[] {
    e.hp = e.hp + e.regen
}

par for (dst, src) in (out.chunks(1024), input.chunks(1024)) {
    blur(dst, src)
}

let pages = par for u in urls[] { fetch(u) }            // a Vec, in the order of `urls`

let total = par for c in samples.chunks(1024) { sum(c) }
            join(0, |a, b| a + b)
```

- **Fan out.** Each iteration is a task of its own, and it owns its item: one element or one
  chunk. It can change the item.
- **Join.** The loop ends when each iteration has ended. So the code after the loop can use the
  buffer again, and an iteration can borrow locals of the function.
- **The value** is a `Vec` with the result of each iteration, in the order of the items. If the
  body gives `()`, the value is `()`.
- `join(start, f)` combines the results in place of the `Vec` (section 4).

| Source | Item |
| --- | --- |
| `v[]` | a reference to one element |
| `v.chunks(n)` | a slice of `n` elements. The last one can be shorter. |
| `0..n` | a number |
| `(a, b)`, each one a source | a tuple. Sources of unequal length stop the program, because a silent cut hides errors. |

`break` and `return` are errors in the body, because other iterations can already run.
`continue` ends its own iteration.

### 2. The checker: two iterations stand for all

A race needs two iterations. Take any two, with the items `i < j`. There is a split point `k`
with `i` in `v[..k]` and `j` in `v[k..]`. The place model already knows that the two sides
of one split are disjoint (ADR 0003, `lemma_split_sides_disjoint`).

So the fact generator treats the loop as this `fork`, for an unknown `k`:

```weft
let (low, high) = v.split_mut(k)
fork(|| { body with an item of `low` }, || { body with an item of `high` })
```

A chunk works in the same way, because `k` can be on the border of a chunk. Two sources are
two splits. **`spec/weft.dl` needs no new rule and no new relation.**

We wrote such pairs by hand and ran the checker. `weft agree` says that the spec gives the
same answers.

| Body of the iteration | Result |
| --- | --- |
| changes a field of its element and reads another field | accepted |
| reads a captured number and another buffer | accepted |
| changes its items in two buffers | accepted |
| pushes to a `Vec` that its element owns | accepted |
| has a parallel loop inside | accepted |
| reads the neighbours in an old buffer and writes a new one | accepted |
| handles an effect of its own; sleeps | accepted |
| `n += 1` on a captured counter | W0405, W0403 |
| reads a neighbour in the buffer that the loop changes | W0405, W0403 |
| writes `out[i]` in another buffer | W0405, W0403 |
| the elements are references, and two can point to one value | W0405 |
| captures an `Rc` | W0401 |
| performs an effect of a handler outside the loop | W0314 |

Each rejection is right, except for `out[i]` with a different `i` in each iteration. The checker
does not follow the values of an index. The message must name the correct form: use `out[]` as
a second source. All messages must name the loop, not a `fork` that the user did not write.

### 3. How many tasks: as many as allowed

The program says what the work is. It does not say how many tasks do it.

- **CPU:** the runtime cuts the items in halves while workers are idle, and a worker runs
  its part as a plain loop. So a million small iterations do not cost a million tasks.
- **GPU:** the parts go to warps, as many as the device gives. With a
  chunk of 32 and `Simd<T, 32>` (ADR 0028), one iteration uses each lane of one warp.
- **A part is only a schedule.** Iterations have separate footprints, so to run some of
  them one after the other gives the same result. This is safe only if an iteration
  cannot wait. If the row of the body has `async`, each iteration gets a task of its own.
  Then 1 000 downloads run at the same time and not in groups.
- **A program cannot ask how many tasks there are.** The number of workers must not change a
  result (the reason is in ADR 0028, section 1).
- **A limit** is a separate need, for example "at most 20 requests at one time":
  `par(20) for u in urls[] { ... }`. It limits what runs, not the result.

The interpreter gives each iteration a task, so the simulator can try each order. It checks
more schedules than any real run has.

### 4. The join

`join(start, f)` combines neighbours in a tree. The shape of the tree depends only on the
number of items: a group of `n` items splits after the largest power of two below `n`.
`start` goes in front, once. No items give `start`.

- So the result is the same for each number of tasks, also when `f` is not associative.
  In Rust, a parallel sum of floats
  [can change from run to run](https://docs.rs/rayon/1.0.2/rayon/iter/trait.ParallelIterator.html).
  For Weft this would break the replay of a seed.
- The parts that the runtime makes must be whole groups of the tree. That is cheap: it cuts at
  the same points.
- `f` runs while iterations run, and more than once at a time. The checker treats it as
  one more task that runs twice, so it cannot change a captured variable.

For a plain left-to-right fold, leave out `join` and use a `for` over the `Vec`.

### 5. Failure and cancel

As for `fork`: if one iteration fails, the others are cancelled at their next suspension
point, the loop waits for them, and it fails. If more than one fails, the rule of `fork`
decides which failure counts. `on abort` runs for linear values. Nothing is new here.

On a GPU, an iteration that can fail or suspend is not allowed. The ADR for the GPU target decides
how a loop says that it wants to run there.

### 6. What it takes

| Stage | Output |
| --- | --- |
| F0 | `len`, `split_at`, `split_mut` and `chunks` for slices. Useful alone: the recursive form then works. |
| F1 | `par for` over `v[]`, chunks and ranges, with a `Vec` as the value: the parser, a `ParFor` terminator in the IR, the two-task facts, the messages, the interpreter, corpus programs |
| F2 | More than one source; `join` |
| F3 | Lean: a step for `n` children, and the lemma that a race of `n` iterations is a race of two |
| F4 | `par(limit)` |
| F5 | Native code: the splitting in `weft-rt`, after stage N5 (ADR 0022) |

F0 to F2 do not need the native compiler. This replaces stage L2 of ADR 0028.

**The proof is F3, and it is the one new claim.** The checker sees two iterations, and `n`
run. Three things must be shown: each pair of items has a split point; the facts of the body
do not depend on which item it has; and a race is always between two tasks.

## Options that we did not take

- **A chain of methods**, `v.par_iter().map(f).reduce(g)`, as in Rust. It is well known, and it
  composes. But `f` is then a function value that the library runs, and the table in
  "Context" shows that the checker loses the partition there. It would need the pair of
  tasks in the summary of each such function. Weft also has no iterator types today. If we want
  the chain later, its last step can become this loop.
- **Partitions that the user sees**, "here is part 3 of 8". Then the number of parts
  can change the result. `chunks(n)` gives the same control with a fixed `n`.
- **A new place step for "the element of this iteration"**. It gives the same answers with one copy of
  the body. But it changes the place model, the spec, the Verus proofs and Lean.
- **A plain `for` that the compiler makes parallel.** The user cannot see if it worked.
- **No check, as in [Chapel](https://chapel-lang.org/docs/primers/forallLoops.html).** Its
  `forall` is close to this design, but it can race on an outer variable or an array.

## Consequences

- `par` becomes a contextual keyword, before `for` or `(`. The effect `par` keeps its name,
  and a function with a `par for` has it in its row.
- The facts have two copies of each body, so a loop in a loop has four. Depth 3 and
  more must be measured. F1 sets a limit if it is slow.
- The interpreter makes one task for each iteration. A recursive `fork` with 4096 leaves took
  1.7 s in a debug build, with the check. Large inputs belong in native code.
- `examples/ecs` can drop its split by hand (`heal_moving`).

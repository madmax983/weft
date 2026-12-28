# ADR 0029: Parallel iterators (`par_iter`)

Status: stages F0 to F2 are built (section 7). The rest is proposed. Date: 2026-12-27.

What Mark asked for (2026-12-26): "tasks should take partitions, having some sort of
fanout par_iter primitive would be a huge dx win". It takes a set of work and partitions it
"across as many parallel tasks as I am allowed". It "covers both fanout on cpu and gpu", and
it ends with a join. He chose the form on the same day: methods, `v.par_iter()`, as in Rust, and
not a loop statement. The rest is a proposal.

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

### 1. The methods

```weft
// Proposed library.
world.entities.par_iter().for_each(|e| { e.hp += e.regen })

out.par_chunks(1024).zip(input.par_chunks(1024)).for_each(|dst, src| blur(dst, src))

let pages = urls.par_iter().map(|u| fetch(u)).collect()      // in the order of `urls`

let total = samples.par_chunks(1024).map(|c| sum(c)).reduce(0, |a, b| a + b)
```

This is fan out, map, and join. A chain has three parts:

| Part | Methods | Meaning |
| --- | --- | --- |
| Source | `v.par_iter()`, `v.par_chunks(n)`, `(0..n).par_iter()` | The items: one element, a slice of `n` elements (the last one can be shorter), or a number |
| Steps | `map(f)`, `zip(other)`, `enumerate()` | What happens to each item. `zip` stops the program if the lengths differ, because a silent cut hides errors. |
| Join | `for_each(f)`, `collect()`, `reduce(start, g)` | Runs the chain and waits for all of it |

- **Fan out.** Each item is a task of its own, and the task owns the item. All steps of one item
  run in its task.
- **Join.** The last method returns when each item is done. So the code after it can use the
  buffer again, and the closures can borrow locals of the function.
- `collect()` gives a `Vec` in the order of the items. `reduce` combines them (section 4).
- **There is no `par_iter_mut`.** Weft has one kind of reference. If a closure changes its item, the
  function has the effect `mut(v[])`, as for each other call.
- **A chain is one expression in the first version.** It must end in a join. It cannot be
  stored, returned or given to a function. An unfinished chain does nothing, so it is an
  error. In Rust it is a warning.

The last rule keeps the first version small. The compiler sees the full chain, joins its steps
into one body, and makes one new terminator of the IR. There is no iterator type to design yet.

### 2. The checker: two items stand for all

A race needs two items. Take any two, `i < j`. There is a split point `k`
with `i` in `v[..k]` and `j` in `v[k..]`. The place model already knows that the two sides
of one split are disjoint (ADR 0003, `lemma_split_sides_disjoint`).

So the fact generator treats the chain as this `fork`, for an unknown `k`:

```weft
let (low, high) = v.split_mut(k)
fork(|| { the steps, with an item of `low` }, || { the steps, with an item of `high` })
```

A chunk works in the same way, because `k` can be on the border of a chunk. Two sources are
two splits. **`spec/weft.dl` needs no new rule and no new relation.**

We wrote such pairs by hand and ran the checker. `weft agree` says that the spec gives the
same answers.

| What the steps do | Result |
| --- | --- |
| changes a field of its element and reads another field | accepted |
| reads a captured number and another buffer | accepted |
| changes its items in two buffers | accepted |
| pushes to a `Vec` that its element owns | accepted |
| starts tasks for the parts of its own element | accepted |
| reads the neighbours in an old buffer and writes a new one | accepted |
| handles an effect of its own; sleeps | accepted |
| `n += 1` on a captured counter | W0405, W0403 |
| reads a neighbour in the buffer that the chain changes | W0405, W0403 |
| writes `out[i]` in another buffer | W0405, W0403 |
| the elements are references, and two can point to one value | W0405 |
| captures an `Rc` | W0401 |
| performs an effect of a handler outside the chain | W0314 |

Each rejection is right, except for `out[i]` with a different `i` in each item. The checker
does not follow the values of an index. The message must name the correct form: use
`zip` with `out.par_iter()`. All messages must name the chain, not a `fork` that the user did not write.

**Closures.** The steps are function values, so we also tested how the checker follows them:

| Step | Result |
| --- | --- |
| a function, `bump` | accepted |
| a closure in a local that both tasks call; it changes its item or reads a capture | accepted |
| the same, but it changes a captured counter | W0405, W0403 |
| a parameter of the function, `f: fn(u64) -> u64`, that gets values | accepted. The caller checks what `f` captures. |
| a parameter of the function, `f: fn(&P)`, that gets the items | W0405, also for a correct `f`. Stage F4 accepts it. |

Only the last row is a false error. The body must assume that `f` can change what it gets, and
it sees one wide place for the items of both tasks. So a user cannot yet write a helper such as
`fn each_enemy(w: &World, f: fn(&Enemy))` with a chain inside. To allow it, the `task_runs` part of the
signature (ADR 0006) must say that two runs get different items. That is stage F4 (section 9).

### 3. How many tasks: as many as allowed

The program says what the work is. It does not say how many tasks do it.

- **CPU:** the runtime cuts the items in halves while workers are idle, and a worker runs
  its part as a plain loop. So a million small items do not cost a million tasks.
- **GPU:** the parts go to warps, as many as the device gives. With a
  chunk of 32 and `Simd<T, 32>` (ADR 0028), one item uses each lane of one warp.
- **A part is only a schedule.** Items have separate footprints, so to run some of
  them one after the other gives the same result. This is safe only if a step
  cannot wait. If a step has `async` in its row, each item gets a task of its own.
  Then 1 000 downloads run at the same time and not in groups.
- **A program cannot ask how many tasks there are.** The number of workers must not change a
  result (the reason is in ADR 0028, section 1).
- **A limit** is a separate need, for example "at most 20 requests at one time":
  `urls.par_iter().limit(20).map(...)`. It limits what runs, not the result.

The interpreter gives each item a task, so the simulator can try each order. It checks
more schedules than any real run has.

### 4. The join

`reduce(start, g)` combines neighbours in a tree. The shape of the tree depends only on the
number of items: a group of `n` items splits after the largest power of two below `n`.
`start` goes in front, once. No items give `start`.

- So the result is the same for each number of tasks, also when `g` is not associative.
  In Rust, a parallel sum of floats
  [can change from run to run](https://docs.rs/rayon/1.0.2/rayon/iter/trait.ParallelIterator.html).
  For Weft this would break the replay of a seed.
- The parts that the runtime makes must be whole groups of the tree. That is cheap: it cuts at
  the same points.
- `g` runs while other items run, and more than once at a time. The checker treats it as
  one more task that runs twice, so it cannot change a captured variable.

For a plain left-to-right fold, use `collect()` and a `for` over the `Vec`.

### 5. Failure and cancel

As for `fork`: if one item fails, the others are cancelled at their next suspension
point, the join waits for them, and it fails. If more than one fails, the rule of `fork`
decides which failure counts. `on abort` runs for linear values. Nothing is new here.

On a GPU, a step that can fail or suspend is not allowed. The ADR for the GPU target decides how a
chain says that it wants to run there.

### 6. What it takes

| Stage | Output |
| --- | --- |
| F0 | `len`, `split_at` and `split_mut` for slices. Useful alone: the recursive form then works. |
| F1 | `par_iter` and `par_chunks`, `map`, `for_each`, `collect`: the type pass, one new terminator in the IR, the two-task facts, the messages, the interpreter, corpus programs |
| F2 | `zip`, `enumerate`, ranges, `reduce` |
| F3 | Lean: a step for `n` children, and the lemma that a race of `n` items is a race of two |
| F4 | Steps that are parameters and get a reference (sections 2 and 9). Then chains as values, with a type `ParIter<T>`, if real programs need them. |
| F5 | `limit(n)`; `filter` |
| F6 | Native code: the splitting in `weft-rt`, after stage N5 (ADR 0022) |

F0 to F5 do not need the native compiler. This replaces stage L2 of ADR 0028.

**The proof is F3, and it is the one new claim.** The checker sees two items, and `n` run. Three
things must be shown: each pair of items has a split point; the facts of the steps do not depend
on which item they get; and a race is always between two tasks.

### 7. F0 to F2 as built

- **There is no new terminator and no new spec rule.** `weft_sema::chain` replaces a chain with
  a two-branch `fork` over a split, before the type pass (`docs/ir.md` 5.29). The checker sees
  that `fork`. The interpreter starts one task for each item instead.
- The slices of `par_iter` and `par_chunks`, and the items, are `@ uniq`. So a step can be a
  function that needs a unique reference.
- `zip` gives the next function two arguments, `|x, y|`. `enumerate` puts the index first.
  `collect` of more than one value gives tuples. The argument of `zip` is a source with no
  steps. Two sources with different numbers of items are a run-time fault.
- `reduce(start, g)` joins neighbours in a tree whose shape comes from the number of items only.
  `g(start, value)` runs one time, at the end. No item gives `start`.
- The checker treats `g` as concurrent with the steps, so a native backend can start a pair
  before the last step ends. **The interpreter ends all steps before the first `g`**, so
  `sim.run` does not try the orders in which the two overlap. This matters only if `g`
  performs effects, such as `print`.
- Chains nest to four levels, because each level makes two copies of its steps.
- `reduce` over linear values can give a false W0601.

### 8. F3 as built

- The Lean machine runs a chain as the interpreter does: one task for each item, and the
  joins `Unit`, `List` and `Tree` (`proofs/lean/Weft/Sem/Machine.lean`, `fanItems`,
  `treeLevel`). The differential test runs two new programs from `main`
  (`crates/weft-interp/tests/programs/parallel_runs.wf`, `parallel_fault.wf`).
- `proofs/lean/Weft/Sem/Fan.lean` proves the first and the third point above. Each pair of
  items has a split point with one item on each side (`split_sides`); the items are disjoint
  and cover the source; and if no item of the low side conflicts with an item of the high side
  for each split point, then no two of the `n` tasks race (`no_race_of_splits`). The same holds
  for the levels of the tree of `reduce` (`no_race_tree`).
- The second point is a hypothesis of the proof: the accesses of a task depend only on the
  number of its item. Each task runs a copy of the closure of the last branch, with only its
  slices and its index changed. A proof against the facts needs a model of races in the Lean
  machine (plan doc `docs/plan/lean-soundness.md` 4.4v).

### 9. Stage F4, as built: steps that are parameters

`fn each_enemy(w: &World, f: fn(&Enemy)) / par { w.enemies.par_iter().for_each(f) }` is accepted, and
so is a call with a correct step. No rule of the spec changed. The facts of the body and of the call
are more exact:

- **The body** has two causes of the false error. It took the places that references in the elements
  point into, also when an element holds no reference. And it said that `f` reads each parameter of the
  body. The first one goes away when the type shows that there is no reference. The caller checks the
  second one, because it knows what `f` captures.
- **The signature** says that the runs of `f` at one time get separate places. The body proves it with
  its own W0405 check. The signature also names the pairs of parameters that must then be separate.
- **The caller** compares what the step captures with the whole footprint of the other run. It does not
  compare the item of one run with the item of the other run.

| A step at the caller | Result |
| --- | --- |
| changes its item; reads a captured number or another buffer | accepted |
| reads the other items and changes none (`all(v, \|p\| p.x + v[0].x)`) | accepted |
| `n += 1` on a captured counter | W0405, W0403 |
| changes its item and reads another item of the buffer | W0405, W0403, W0312 |
| changes both items of `both(v, v, step)` | W0405 |

A helper can give its step to another helper. We compared 14,900 random callers with the same code
written inline: no caller was accepted where the inline form has a race.

These cases still give an error for a correct program:

- An element type with a reference, a function value or a type parameter (`fn each<T>(v: &Vec<T>, ..)`).
- Two steps that change parts of one item (`{ f(p); g(p) }`), if one reads or changes what the other
  one changes.
- A helper that is a closure value.
- A helper that splits its slice, calls itself in two tasks and gives each call its step.

Chains as values (`ParIter<T>`) are not built. No program has needed them.

## Options that we did not take

- **A loop statement**, `par for c in v.chunks(1024) { ... }`. It was the recommendation: a body has
  no function values to follow. Mark chose the methods. Later tests showed that the checker
  follows the closures of a chain, so the price is small: only stage F4.
- **`par_iter` as plain library code**, a function that splits and calls itself. The last
  row of the closure table rejects it. The compiler must know the chain. F4 does not change this: a
  function that calls itself in two tasks with the same step is still a false W0405.
- **Partitions that the user sees**, "here is part 3 of 8". Then the number of parts can change the
  result. `par_chunks(n)` gives the same control with a fixed `n`.
- **A new place step for "the element of this task"**. It gives the same answers with one
  copy of the steps. But it changes the place model, the spec, the Verus proofs and Lean.
- **A plain `for` that the compiler makes parallel.** The user cannot see if it worked.
- **No check, as in [Chapel](https://chapel-lang.org/docs/primers/forallLoops.html).** Its
  `forall` also lets the runtime group the work, but it can race on an outer variable or an
  array.

## Consequences

- There is no new syntax and no new keyword. A function with a chain has the effect `par`
  in its row, as with `fork`.
- The first version knows these methods by name. With F4 a user can write a
  helper that gets a step, but not a new method of a chain.
- The facts have two copies of the steps, so a chain in a chain has four. Depth 3 and more must
  be measured. F1 sets a limit if it is slow.
- The interpreter makes one task for each item. A recursive `fork` with 4096 leaves took 1.7 s
  in a debug build, with the check. Large inputs belong in native code.
- `examples/ecs` can drop its split by hand (`heal_moving`).

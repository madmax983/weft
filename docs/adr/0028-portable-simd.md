# ADR 0028: Portable SIMD

Status: proposed. Date: 2026-12-26.

This is a design only. Nothing is built. Section "Open choices" lists what Mark decides.

## Context

VectorWare compiles ordinary Rust for Nvidia GPUs. Each `std::thread` runs on one warp, and
each lane of a `Simd<T, 32>` runs on one lane of that warp. They report that one source,
with no `unsafe` and no GPU code in it,
[beats CUDASW++ 4.0](https://www.vectorware.com/blog/beating-cuda-with-ordinary-rust/) by
4 % to 18 % on five GPUs. These are their own numbers. Nobody has repeated them yet.

The idea for Weft is to use a SIMD value as the common form for CPUs and GPUs. One part of
it is urgent: stage N1 of the native compiler fixes the types and the layouts of the LIR
(ADR 0022). A vector type is cheap to add before that stage and expensive after it.

The rest is not urgent, and this ADR does not add a GPU target. It makes sure that we do not
close the door.

### What the hardware has

| Hardware | Lanes that run together | `Simd<u32, 32>` in registers | Values that fit in the registers |
| --- | --- | --- | --- |
| x86-64 with AVX2 | 8 of `u32` | 4 of 16 | 4 |
| x86-64 with AVX-512 | 16 of `u32` | 2 of 32 | 16 |
| ARM with NEON | 4 of `u32` | 8 of 32 | 4 |
| Nvidia | [32](https://www.vectorware.com/blog/simd-on-gpu/) | one lane each | not measured |
| Apple GPU | [32](https://dawn.googlesource.com/dawn/+/HEAD/docs/tint/extensions/subgroup_size_control.md) | one lane each | not measured |
| AMD Instinct | [64](https://rocm.docs.amd.com/en/docs-10.2.0/reference/gpu-specs.html) | one lane each, half of them idle | not measured |
| AMD Radeon | [32 or 64](https://rocm.docs.amd.com/en/docs-10.2.0/reference/gpu-specs.html) | one lane each at 32 | not measured |
| Intel GPU | [8, 16 or 32](https://www.intel.com/content/www/us/en/docs/oneapi/optimization-guide-gpu/2023-0/sub-groups-and-simd-vectorization.html) | one lane each at 32 | not measured |

So 32 is a good number for most GPUs. On a CPU it works, but only a few values of 32 lanes
of `u32` fit in the registers. With `u8`, 32 lanes are one AVX2 register. The best number
depends on the element type and on the machine.

### What we measured

**The checker.** We used an `extern type` with the property `copy` in the place of a SIMD
type, and `extern fn` for its operations. Today's checker already gives the answers that
we want:

| Program | Result |
| --- | --- |
| Two tasks use the same SIMD value. | accepted |
| A SIMD value lives across a `multi` operation that resumes twice. | accepted |
| Two branches of a `fork` store into the two halves of a `split_mut`. | accepted |
| Two tasks store into the same slice. | W0405 |
| One task stores into a slice, and another one loads from it. | W0405 |
| `&v[0]`, where `v` is a SIMD value | W0104: the type has no elements |

**LLVM.** We compiled one addition of `<32 x i32>` with clang 18. It becomes 4 instructions
for AVX2, 2 for AVX-512 and 8 for NEON. For Nvidia it becomes 32 scalar additions *in each
lane*. LLVM does not spread a vector over a warp. That step must be ours.

**What the language lacks.** Some things that a SIMD kernel needs do not exist yet:

- There are no floats, no bit operators and no wrapping arithmetic.
- A generic parameter can be a type, but not a number.
- An array literal is an array only as the value of a struct field. In a `let`, an argument
  or a result it is a `Vec`, also if the type says `[u64; 4]`. An array of numbers is moved,
  not copied.
- A slice has no `len` and no `split_mut`.
- We found no accepted program that gives each task of a loop its own part of one buffer.
  `for c in v[] { s.spawn(|| work(c)) }` is W0405, because all elements are the one place
  `v[]`. `fork` gives two parts. A GPU needs thousands.

The last point matters most. Lanes are of little use on a GPU without many tasks.

## Decision

### 1. The lane count is in the type

`Simd<T, N>` holds `N` values of the number type `T`. `N` is 2, 4, 8, 16, 32 or 64. It is a
literal, or a lane parameter of the function:

```weft
// Proposed syntax.
fn total<lanes N>(v: &[u32]) -> u64 {
    let sum: Simd<u64, N> = Simd.splat(0)
    let i = 0
    while i < v.len() {
        sum = sum + Simd.load_or(v, i, 0).widen()   // lanes past the end are 0
        i += N
    }
    sum.reduce_add()
}

let a = total<32>(samples)
```

- The compiler makes one copy of the function for each `N`, as for a type parameter.
- **`N` is a part of the meaning, not a hint.** The result of a program does not depend on
  the machine. A machine with fewer lanes uses more instructions. A machine with more lanes
  leaves some idle.
- **A program cannot ask for the lane count of the machine.** If it could, the interpreter,
  a simulation and two machines could give different results for the same seed. That would
  break replay, and the comparison of native code with the interpreter (ADR 0022, section 7).

The guide for users is short. Write a kernel with `<lanes N>`. Call it with 32 if a GPU can
run it, else with the number that is fastest on your CPUs.

`N` is a power of two because each GPU group is one, and because a reduction then halves
evenly (section 3).

### 2. A SIMD value is plain data

- `T` is an integer type, and later a float. It is never a reference, a struct or a `Vec`.
- The value is `copy` and `portable`. It has nothing to drop.
- **A lane is not a place.** `&v[0]` does not exist. `v.lane(i)` gives a copy of one lane,
  and `v.with_lane(i, x)` gives a new vector.
- A load reads the elements of a slice. A store has the effect `mut(s[])`, like a loop that
  writes the elements.

So `spec/weft.dl` needs no new rule and no new relation. The table above is the evidence.
The borrow rules and the race rules see a load or a store, never a lane.

### 3. The operations

| Group | Rule |
| --- | --- |
| `+` `-` `*` and `/` | On each lane. **Checked**, as for one number: an overflow in any lane stops the program. |
| `wrapping_add`, `saturating_add` and so on | The author asks for the other behavior by name. |
| comparison: `a.lt(b)`, `a.eq(b)` | Gives a mask. `<` and `==` on vectors are errors, because they look like one `bool`. |
| `m.select(a, b)`, `m.any()`, `m.all()`, `m.count()` | Use a mask. |
| `a.add_where(m, b)` and so on | The lanes that are off keep `a`, and they cannot overflow. |
| `load`, `store` | Checked bounds. `load_or` and `store_within` accept the end of a slice. |
| `gather`, `scatter` | Checked bounds for each lane that is on. If two lanes write one element, the highest lane wins. |
| `reduce_add` and so on | Adds lane `i` to lane `i + N/2`, then again with half the lanes, down to one. |
| shuffles | The pattern is a constant in the first version. |

Three of these need a reason:

- **Checked arithmetic.** Rust
  [wraps in a SIMD type](https://doc.rust-lang.org/std/simd/struct.Simd.html), although it
  checks one number in a debug build. Then a kernel that moves from numbers to lanes changes
  its meaning silently. Weft checks each number in each build. The cost can be small: lane
  operations have no effects, so the compiler can collect the overflow bits and test them
  once, before the next store, branch or effect. We must measure this before we promise it.
- **`add_where`.** `m.select(a + b, a)` also adds in the lanes that are off. With checked
  arithmetic it could stop the program for a lane that nobody wants.
- **The order of a reduction.** The order of additions changes a float result. This order
  is the natural one for registers and for warps, and it is the same everywhere.

### 4. Divergence is a mask

`if` and `while` take a `bool`. A mask is not a `bool`. So all lanes of a task always take
the same path, and code where lanes differ says so:

```weft
while inside.any() {
    steps = steps.add_where(inside, one)
    ...
}
```

- A `perform`, a call of a function and a `spawn` happen once for the task, not once for
  each lane. The effect rules, the handlers and `on abort` do not know about lanes.
- `Mask<N>` has one bit for each lane. It does not depend on the element type.

This is the main reason to take vectors and not the model of CUDA, where each lane is a
thread of its own. There, each branch can split the lanes, and each rule of Weft would have
to say what happens to the half that did not come.

### 5. What the LIR gets

This part must be settled before stage N1.

- Two types: a vector of `N` numbers, and a mask of `N` bits.
- A small set of operations: on each lane, select, load, store, gather, scatter, reduce and
  shuffle. They have no names from LLVM, from x86 or from PTX.
- The layout in memory: a vector is `N` elements in a row, with the alignment **of one
  element**. Then any part of a `&[u32]` can be loaded, and a CPU and a GPU can share a
  buffer. A mask is `N` bits, in at least one byte. Rust gives a vector a larger alignment.
- The lowering to a CPU cuts a vector into registers. LLVM does this today, one operation at
  a time. A later step can cut a whole run of operations, because lanes are independent:
  first the lanes 0 to 7, then 8 to 15. Then more values fit in the registers.

The proof work is small. In the Lean machine a vector is a list of `N` numbers, and an
operation on each lane is a map. One lemma for each operation says that the two halves
together are the whole. This covers each cut.

### 6. The GPU, later

A GPU target needs an ADR of its own. The mapping would be: **a task is a warp, a lane is a
lane.** Weft has three things that help:

- Tasks that run together have separate footprints. This is the rule that GPU code needs,
  and CUDA does not check it.
- Scopes end their tasks, so a kernel can borrow a buffer of the host.
- Rows say what a function can do. A kernel can be a function with no standard effect in its
  row. An in-place handler clause (ADR 0022, section 2) is a call, so it can work there. Two
  stacks for each task, `multi` clauses, timers and I/O stay on the host.

It also has two hard parts:

- **All lanes must agree on each plain number.** Each lane runs the code for the plain
  numbers too. If 32 lanes each do `x += 1` on shared memory, the result can be wrong. So
  one lane must do each plain store, and the others must wait for it. The proof needs the
  statement "all lanes have the same plain values and are at the same point".
- **LLVM can move an operation that joins lanes.** Ordinary optimizations
  [change its meaning](https://llvm.org/docs/ConvergentOperations.html), so each one needs a
  mark. VectorWare had to change the compiler for this, and they are
  ["not yet confident"](https://www.vectorware.com/blog/simd-on-gpu/) that they cover each
  case.

A shuffle with an irregular pattern is slow on a GPU, and so is a `scatter` where two lanes
can write one element. The meaning stays the same.

### 7. Stages

| Stage | Output | When |
| --- | --- | --- |
| L0 | The LIR has the vector type, the mask type and their layout | in N1 |
| L1 | Bit operators, wrapping arithmetic, array literals and copies, `len` and `split_mut` of a slice | any time; useful without SIMD |
| L2 | Tasks over the parts of one buffer: a loop where each task gets its own chunk. ADR 0029 (proposed) has the design. It needs no new rule. | after L1 |
| L3 | `Simd`, `Mask` and lane parameters for integers, in the checker, the interpreter and Lean | after gate 1a |
| L4 | The CPU lowering. A test compares it with the interpreter for each operation and each `N`. | after N2 |
| L5 | Floats, with an ADR: rounding, NaN and printing must be the same everywhere | after L3 |
| L6 | An experiment: one kernel on one Nvidia GPU, against the same source on a CPU. A BLAKE3 kernel needs only integers, so this does not wait for L5. | after L2 and L4 |

L6 decides if a GPU target is worth its price. Before that we claim nothing about speed.

## Open choices

1. **The lane count.** Recommended: in the type, with lane parameters (section 1). The
   others are "only 32" and "the machine decides", both below.
2. **Overflow in a lane.** Recommended: checked, with other behavior by name (section 3).
   The other option is to wrap, as Rust does. It is faster for sure, but the same `+` then
   has two meanings.

## Options that we did not take

- **Only 32 lanes.** It is the simplest, and it fits most GPUs. But 32 lanes of `u64` are 16
  NEON registers, half of all that there are. A kernel for CPUs would have no good form.
- **The machine decides**, as in
  [Highway](https://google.github.io/highway/en/master/quick_reference.html). This is the
  fastest form on CPUs, and it covers ARM SVE and RISC-V. But the lane count can then change
  the result. Also, such a type has no size at compile time, so it cannot be in a struct.
  Rust still [works on this](https://goals.rust-lang.org/2026/scalable-vectors.html).
  If we need it later, a build can pick `N` for a lane parameter, and a simulation records
  the pick as an input, next to the seed.
- **One program for each lane**, as in CUDA and ISPC. Section 4 has the reason.
- **Leave it to the optimizer.** LLVM turns some loops into vectors, but a small change of the
  source can stop it, and nothing tells the author. It also does not help a GPU.
- **A library over `[T; N]`.** Without lane parameters and traits, it would need one type for
  each pair of `T` and `N`. The LIR would see loops and not vectors.
- **`Simd` with a lane that is a place.** `&v[0]` would force the vector into memory, and it
  would need a step in the place model.

## Consequences

- Stage N1 grows by two types. A program that does not use them does not change.
- ADR 0022 stays as it is. LLVM lowers vectors for a CPU, and our own generator (NV7) can
  start with one number at a time, because the meaning allows it.
- `lanes N` is the first generic parameter that is not a type. The IR and the type pass need
  it. The length of an array could use the same mechanism later.
- A user can pick a bad `N`, and the program is then correct but slow. `weft build` could
  report how many registers a value needs.
- L1 and L2 are gaps of the language today. They are worth work without any GPU.

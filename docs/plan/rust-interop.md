# Plan: Rust interop (Track I)

Design: `docs/adr/0023-rust-interop.md` (proposed). Date: 2026-12-22. Nothing is built.
The experiments below were throwaway code. They are described here so that a later stage
can repeat them.

## 1. What the checker does today

Probes on `main` at d35d82a, with `extern fn` in the place of Rust.

| Program | Today | Rust needs |
| --- | --- | --- |
| Use a result `&Node in d..` after a call with `mut(d)` | W0301 | the same |
| `both(d, d)` where `both` has `mut(a)` | W0312 | the same (`&mut` is unique) |
| `readers(d, d)`, no `mut` | accepted | the same |
| A callback writes `w.score` while `w` is an argument | W0312, W0405, W0403 | the same |
| A callback performs an effect that the caller handles | W0314 | the same (a Rust frame in a continuation) |
| A callback adds to a local counter | W0403, W0405 | accept for `FnMut` |
| Mutate through a result `&Node in d..` | **accepted** | reject, if it is a Rust `&` |
| The same, with `@ shared` on the result of the `extern fn` | **accepted** | reject |
| A callback performs `fail` | **accepted** | refuse |
| A callback calls `sleep` | **accepted** | only in a `blocking` call, on the pool thread |
| `&Pin` (`!Move`) or `&L` (linear) with `mut` | **accepted** | refuse |
| A nonportable value goes into a `blocking` call, or is its result | **accepted** | reject (the pool is another thread) |

The bold rows are not bugs of Phase 1: an `extern fn` has no meaning there. They are the
new rules of ADR 0023, section 5. The last row matters for each `extern fn`, not only for
Rust.

## 2. Experiments

Tools: rustc 1.97.0 (stable), a nightly Miri, 4 cores.

### 2.1 The end of a block

A scanner of about 40 lines knows strings, raw strings, characters, lifetimes and nested
comments. For each `.rs` file that `proc-macro2` can read, we put the file in braces, added
text after it, and compared the end with the known one. Files: the source of the Rust
standard library and 74 crates.

Result: 6165 files, 117 MB, 0 wrong.

### 2.2 Glue on stock rustc

A C program stood for compiled Weft code. The glue used `regex`, `serde`, `serde_json` and
`maud`. All of this worked on stable:

- A Rust `HashMap<Key, u64>` in a buffer of the caller, by value. `Key` belongs to the
  caller: `Hash`, `Eq` and `Drop` call back. 100 inserts gave 100 drops.
- `#[derive(Serialize)]` on the twin of a `Player` struct, and `json!` and `html!` in a block.
- A panic in the block stopped at the glue.
- The probe, read from the object file without running it:

| Type | Size | Align | Needs drop | `Send` | `Sync` |
| --- | --- | --- | --- | --- | --- |
| `regex::Regex` | 32 | 8 | yes | yes | yes |
| `Rc<u8>` | 8 | 8 | yes | no | no |
| `Cell<u8>` | 1 | 1 | no | yes | no |
| `MutexGuard<u8>` | 16 | 8 | yes | no | yes |
| `HashMap<Key, u64>` | 48 | 8 | yes | yes | yes |

- Build time (debug): 7.6 s for the first build with the crates, 0.2 s after a change in a
  block. The errors of cargo in JSON give byte offsets, so they can map back to the `.wf`
  file.

Two lessons for the glue generator:

- Twins must be in a module that the block cannot see into. Else safe code can build a
  string twin from a bad pointer. With a separate module rustc rejects this (E0451).
- `#[forbid(unsafe_code)]` does not see an `unsafe` that comes from a `macro_rules!` of
  another crate.

### 2.3 References (Miri)

The Weft side held raw pointers. Each Rust function was safe, behind a pointer shim.

| Weft does | Stacked Borrows | Tree Borrows |
| --- | --- | --- |
| gets `r` from a `&` method, writes through `r` | UB | UB |
| gets `r` from a `&mut` method, reads the parent, writes through `r` | ok | UB |
| gets `r` from a `&mut` method, reads the parent, reads `r` | ok | ok |
| gets two `&mut` results from one parent, uses both | UB | UB |
| gets `r` from a `&` method, reads the parent, reads `r` | ok | ok |
| has two names for one object, and uses them one call at a time | ok | ok |

The last row is why the two languages fit: an alias in Weft is harmless, because each call
makes a new Rust reference. W0301 rejects the fourth row when the row of the method says
`mut(d)`. The first and the second rows need new rules. The first version has no `&mut`
results, so it needs only the rule for the first row.

### 2.4 Suspending under a Rust frame

Two coroutines (`corosensei`) on one thread stood for two tasks. Each called
`scoped_tls::ScopedKey::set`, a safe function, and suspended in its callback. Task A ended
first, then B. The key then pointed into the ended task A, and a read gave freed bytes.

No code in the two tasks was `unsafe`, and no task moved to another thread. So pinning the
task is not enough. A task must not suspend while a Rust frame is on its stack.

## 3. Stages

Each stage has a corpus program with a bad case and a clean case, and follows ADR 0002 for
a rule change.

| Stage | Content | Needs | Done when |
| --- | --- | --- | --- |
| I0 | Accept the design. Fix the syntax. | Mark | the ADR is accepted |
| I1 | Rules for foreign calls: read-only results, callbacks, linear, `!Move`, `portable` values to and from `blocking` calls. For `extern fn` too. | gate 1a | the bold rows of section 1 have codes |
| I2 | Parser and types: `rust!`, `rust { }`, `rust type`, `#[rust(...)]`. | I0 | the corpus parses, and each operand has a type |
| I3 | Glue and probe generator. Errors at `.wf` places. Miri on the glue. | I2 | `weft check` shows the errors of rustc |
| I4 | Blocks in the interpreter: `weft run` builds the interpreter with the glue. | I1, I3 | a program with `regex` and `json!` runs |
| I5 | Derives and generic instances with Weft types. | I4 | `HashMap<Key, _>` and `Serialize` work |
| I6 | Native: one static library with the runtime, layouts, stacks. | the native compiler | the same corpus runs natively |
| I7 | Later: async crates, `&mut` results, import of a crate, a Weft library for Rust. | I6 | its own design |
| I-SAFE | The Lean contract of a Rust call, and the proof. | I1, Track M | ADR 0023, section 7 |

I4 comes before the native compiler. So users can try blocks early, and the rules get
tests from real crates.

## 4. Open questions

- **A value that must stay on one thread** (a GUI handle) cannot go into a `blocking` call.
  It may need a task that owns a thread.
- **A twin of a type with references.** The first version refuses it.
- **A drop that waits.** The compiler can see that a type has a drop. It cannot see what the
  drop does.
- **Layout.** Weft must fix the layout of a type that has a twin. The native compiler
  decides if other types can differ.

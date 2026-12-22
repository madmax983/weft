# ADR 0023: Rust interop and `rust!` blocks (Track I)

Status: proposed. Date: 2026-12-22. Plan and measurements: `docs/plan/rust-interop.md`.

What Mark asked for (2026-11-28): "rust interop in general, and very specifically rust
macros", and "just like in rust you can do !asm, it would be so fun to do !rust". The rest
of this ADR is a proposal. Section "Open choices" lists what Mark still decides. Nothing
is built. The work starts after gate 1a.

## Context

A new language has no libraries. Rust has many, and Rust is the language whose rules are
nearest to ours. So a call into Rust can carry much more than a call into C can.

Today Weft has `extern fn`. Its signature is a claim that nobody checks, and there is no
compiler that links to it.

Other projects show what is possible:

| | How it works | What we take | What we do not take |
| --- | --- | --- | --- |
| [Valen, "Golden Spike"](https://verdagon.dev/blog/golden-spike-reviving-vale-valen) | Runs rustc as a library, with a patch of about 100 lines, and mixes generics of both languages. Valen also has group borrowing. | A result can point "somewhere inside `self`". We have this place already: `in d..`. | The patched rustc. Its author calls it "definitely not upstreamable". |
| [Zngur](https://hkalbasi.github.io/zngur/how_it_works.html) (C++) | Generates Rust glue. Each value crosses as a pointer. Size and alignment are asserted. | This is our base. | Sizes that the user writes by hand. |
| [inline-rust](https://github.com/harpocrates/inline-rust) (Haskell) | Rust code in a quotation, with typed inputs. | The idea of a block. | No safety story. |
| [Omniglot](https://sns.cs.princeton.edu/assets/papers/2025-omniglot-schuermann.pdf) | Puts untrusted C in a sandbox and validates each value. | The list of what can go wrong at a boundary. | The sandbox. Safe Rust gives valid values. |

The Valen author says that memory safety across that boundary is
[not proven](https://verdagon.dev/blog/boundary-memory-safety). That is the part we must
do better.

## Decision

### 1. Rust checks almost all of the claim

The compiler turns the Weft signature of a block into a Rust signature, and rustc checks
the block against it.

| Part of the Weft signature | Rust form | Checked by |
| --- | --- | --- |
| types | types | rustc |
| what the block changes: `mut(d)` | `&mut` or `&` | rustc |
| where a result points: `&T in d..` | a lifetime, `&'d T` | rustc |
| `portable` | `Send` and `Sync` | rustc |
| how often and where a callback runs | `Fn`, `FnMut`, `FnOnce`, `Send`, `'static` | rustc |
| the named effects: `net`, `fs`, `blocking` | nothing | **nobody** |

So only the named effects are a claim. Section 6 deals with them.

### 2. The block

```weft
fn slug(title: String) -> String {
    rust!(title) -> String / pure {
        let re = regex::Regex::new(r"[^a-z0-9]+").unwrap();
        re.replace_all(&title.to_lowercase(), "-").into_owned()
    }
}

fn bump(counts: &Vec<u64>, by: u64) / mut(counts[]) {
    rust!(mut counts[], by) / pure {
        for c in counts.iter_mut() { *c += by; }
    }
}
```

- `rust!` takes a list of operands, as `asm!` does. The block sees nothing else.
- An operand is a place. `x` gives `&T` (or a copy, for plain data), `mut x` gives
  `&mut T`, and `move x` gives the value.
- The result type and the row follow the operands. With no row, the block has the row `io`.
  `/ pure` states an empty row. It is a new word, valid only for foreign code.
- The text inside is Rust. The lexer needs only the end of the block. A scanner of about
  40 lines found the right brace in all of 6165 Rust files (117 MB).
- An error of rustc is shown at its place in the `.wf` file.

A `rust { }` item at the top of a module holds Rust items: `use`, functions, traits and
`macro_rules!`. The blocks of that module can use them. An opaque Rust type gets a name:

```weft
rust type Regex = "regex::Regex"
rust linear type Tx = "db::Transaction"
    on abort = rollback
```

The second line gives Weft something that Rust does not have: a transaction that the
Weft code cannot forget.

### 3. Rust macros

| Use | Works? | How |
| --- | --- | --- |
| Call a macro: `json!`, `html!`, `format!`, `vec!` | yes | write it in a block; rustc expands it |
| Define `macro_rules!` for blocks | yes | in a `rust { }` item |
| Derive on a Weft type: `Serialize`, `clap::Parser` | yes | see below |
| Attribute macro on a Weft function: `#[tokio::main]` | no | it rewrites a body, and this body is not Rust |
| A Rust macro that makes Weft code | no | a later project, see "Open choices" |

**Derives on Weft types.** The compiler generates a Rust twin of the Weft type, with the
same fields and layout. The attributes go to the twin unchanged:

```weft
#[rust(derive(serde::Serialize), serde(rename_all = "camelCase"))]
struct Player { hp: u64, display_name: String }
```

Each block then sees `Player` as a Rust type that implements `Serialize`. We tested this
with `serde`, `serde_json` and `maud`.

### 4. How it compiles: stock rustc and generated glue

1. The Weft front end collects each block, each Rust type and each generic instance.
2. A **probe** crate gives the size, the alignment, `Send`, `Sync` and "needs drop" of each
   opaque type. The compiler reads the numbers from the object file and runs nothing, so
   cross compiling works.
3. A **glue** crate holds the twins, the blocks (as safe functions) and one `extern "C"`
   function for each call. Each argument crosses as a pointer. Constant assertions check
   the layouts again.
4. `cargo` builds the glue as a static library, and the Weft linker adds it. The Weft
   runtime is a Rust library too, and two Rust static libraries would each bring their own
   `std`. So the glue crate depends on the runtime, and the result is one library.

Generics work without a patch, because Weft knows each instance before rustc runs.
`HashMap<Key, u64>` with a Weft `Key` works: the twin of `Key` implements `Hash`, `Eq` and
`Drop` by calls into Weft. Valen's first version on stock tools could not do this, and that
led to the patch.

The price is a second compiler in the build, and no inlining across the boundary by default.
The native compiler uses LLVM from the start (Mark, 2026-12-22; ADR 0022). So link-time
optimization across the two languages is possible later. It needs a clang and a rustc with
LLVM versions that fit. We did not test it.

### 5. What Rust does not promise

Safe Rust keeps memory valid. It does not know the other rules of Weft. Each of these is
a rule for the checker, or a refusal.

| Danger | Example | Rule |
| --- | --- | --- |
| **A task suspends under a Rust frame** | Two tasks are inside `scoped_tls::set`, and end in the wrong order. Safe Rust then reads freed memory. We ran this. | A callback cannot suspend its task or give a handler a continuation that holds a Rust frame. In a `blocking` call the callback runs on the pool thread, and a wait blocks that thread. |
| **An abort skips Rust frames** | `fail` in a callback | Refused in the first version. The callback returns a `Result`. |
| **A write through a Rust `&`** | A block returns `&T in d..`, and Weft code mutates through it. Miri reports undefined behavior. The checker accepts this for an `extern fn` today. | A reference that comes from a Rust `&` is read-only (a new rule, near W0402). A block cannot return `&mut` in the first version. |
| **A linear value is lost** | `std::mem::forget` is safe | A linear Weft value cannot move into Rust, and `&mut` to it is refused. |
| **A `!Move` value moves** | `std::mem::swap` through `&mut` | Only `&` to a `!Move` value. |
| **A value on the wrong thread** | An `Rc` in a `blocking` call, which runs on the pool; a `MutexGuard` that such a call returns | Each value that crosses to or from the pool must be `portable`: operands, captures of callbacks, and the result. |
| **Changes behind `&`** | `Cell`, `Mutex` | Memory stays safe. The row does not show the change. The documentation of the type must say it. |
| **A slow or silent drop** | A drop that joins a thread | Drops of Rust types run inside the glue. A type whose drop waits must be declared `linear`, with an explicit close. |

Two rules of today already fit. W0312 rejects a mutated argument that overlaps another
argument, which is what `&mut` needs. W0405 keeps other tasks away from the operands while
the call runs.

Rust also gives us precision. The checker assumes today that foreign code can run a
callback on two threads at one time, because an `extern fn` cannot say more. `FnMut` says
it: one run at a time. So a callback that adds to a counter can be accepted.

**Panic.** A Rust panic never crosses into Weft. The glue catches it. The recommended
result is that the run stops, as for an index out of bounds in Weft today.

**Cancel.** A cancelled task waits until its Rust call ends, because Rust still holds the
operands.

### 6. Effects and authority

A Rust block can open a file and nobody sees it. That would break the promise that a JSON
parser with no authority cannot use the network. So:

- With no row, a block has the row `io`. A smaller row is a **claim**.
- `weft deps` lists each claim, with its file and line, and each `unsafe`.
- A dependency that uses Rust, or that declares an `extern fn`, needs the word `foreign` in
  its `authority` (ADR 0024). This also closes a hole of today: a dependency with
  `extern fn send(s: String) / log` passes with the authority `log`.
- `unsafe` in a block is an error, unless the package sets `rust_unsafe = true`. The lint
  for this does not see `unsafe` that a macro of another crate hides. That is trust in the
  crate, as in Rust.
- Crates run build scripts and procedural macros on the machine of the developer. `foreign`
  covers this too. A sandbox is a later question for Rust itself.

Crates are in `[rust-dependencies]` of `weft.toml`, with the syntax of Cargo. Cargo
resolves them, and the `Cargo.lock` is kept.

**Simulation.** `sim.run` cannot control Rust. In a simulation a block with a row other
than `pure` stops the run with an error. A `pure` block can still break replay, for example
through the random order of a `HashMap`. The test runner can run a seed two times and
compare.

### 7. What we prove

The goal is a theorem, as for the rest of the language (I-SAFE): *an accepted program with
Rust blocks has no undefined behavior, if each crate is sound and the glue meets its
contract.*

- In the Lean machine (Track M), a Rust call is a step with a contract: it changes only the
  `mut` operands and Rust-owned state (see below), it keeps no reference that the signature
  does not show, it gives valid values, it runs a callback only as its bound allows, and it
  captures no continuation.
- **Rust-owned state** is what an opaque Rust value holds behind a `Cell`, a `Mutex` or a
  similar type, and the statics of Rust. Safe Rust can change it through `&`. The machine
  gives it no Weft place, and each Rust call can change it. Weft code reaches it only
  through a block. A result `&T in d..` stays valid until something mutates or frees `d`,
  because the borrow rules of Rust give this also for types with such state. Two tasks can
  share such a value only if it is `Sync`. A twin has no such state in its Weft fields.
- The rules of section 5 go into `spec/weft.dl`, and the proof shows that they give Rust
  what Rust needs: no write by Weft to a `&` operand, and no other access to a `&mut`
  operand, during the call.
- The trust base grows by rustc, the crates, their `unsafe`, and the glue generator. The
  glue is small and has a fixed form. Miri runs the glue of the corpus in CI.

A program with no Rust has the same theorem as today.

## Open choices

Mark decided the first two. The others have a recommendation, and the design works with
either answer.

1. **What "Rust macros" means.** Decided by Mark (2026-12-22): first use the macros of Rust
   crates, as in section 3. Macros that make Weft code are a later project with its own ADR.
2. **Operands.** Decided by Mark (2026-12-22): a list, `rust!(title, mut counts[])`, as in
   `asm!`. The other option was that a block takes each Weft local that it names. That is
   shorter, but the reader no longer sees what crosses the boundary.
3. **A Rust panic.** Recommended: stop the run. The other option is the effect `fail`. Then
   a server survives a bug in a crate, but each block has `fail` in its row.
4. **When.** Recommended: after gate 1a. Blocks can come to the interpreter before the
   native compiler, because the interpreter is a Rust program: `weft run` builds it together
   with the glue and copies values in and out.

## Options that we did not take

- **A patched rustc.** It gives the deepest generics. But it ties each Weft release to one
  rustc, and rustc has no stable internal interface. Stock tools did each
  case that we tried.
- **Rust bindings by hand** (`extern fn` and C types). Rustc would not check the claim, and
  macros would not work.
- **Import a whole crate from its documentation data.** Useful later, for calls with no
  block. The JSON output of rustdoc is not stable, and a signature alone does not give
  macros.
- **Rust in a sandbox** (WebAssembly or another process). Safe, but each value is copied,
  and references into Weft data are not possible.
- **Async Rust in the first version.** A Rust future can be polled from a Weft task, and
  dropping it is a cancel. But most async crates need the Tokio runtime, and Weft has one
  runtime. This is stage I7.

## Consequences

- The native compiler needs `extern "C"` calls and callbacks, a C-like layout for types with
  a twin, and the layout of opaque types before it lays out its own. ADR 0022 (proposed)
  has room for all of them.
- Rust code needs a normal stack. In ADR 0022 each task has its own deep stack. A stackless
  task calls Rust on the stack of its worker.
- In ADR 0022 an abort is a branch on a returned status, with no unwind tables. So an abort
  can never pass a Rust frame, and the rules of section 5 for callbacks are necessary.
- The rules of section 5 are rule changes, so they follow ADR 0002 and ADR 0020.
- A package with Rust needs a Rust toolchain. A package with no Rust does not.

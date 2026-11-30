# Typed ECS prototype

A small ECS written in Weft. It has two archetypes with dense component columns,
generation-checked entity handles, row migration, and deferred structural commands.
It uses only the current language and prelude. It needs no compiler changes.

The example uses the three parts of the checker:

- Places: system signatures name the component columns that they change
  (`mut(w.moving.positions[])`). A component reference stays valid across a system
  that changes only elements.
- Effects: systems ask for structural changes with `defer` from the `Commands`
  effect. The handler of the frame decides what a command does.
- Linear types: the frame's `CommandBuffer` is linear. It must reach the barrier.
  If a system fails, its `on abort` discards the commands.
- Tasks: `parallel_frame` runs the systems in parallel stages. The checker proves
  that the tasks of a stage do not conflict (W0405). No run-time scheduler is
  needed for this.

## Run

From the repository root:

```sh
cargo build --release -p weft-cli
./target/release/weft run --oracle examples/ecs/ecs.wf
./target/release/weft test --oracle examples/ecs/ecs.wf
cargo test -p weft-interp --test ecs
```

The demo creates 64 entities. Every second entity has velocity. It runs 10 parallel
frames. Each frame runs movement, damage, dead-entity collection and an arena check
in two parallel stages, and then flushes its commands. No entity dies in the demo.
The expected output is the same on each seed and number of workers:

```text
entities=64 ticks=10 checksum=12768
```

The Rust integration test also runs all Weft test blocks on the IR engine with four
`(seed, workers)` schedules, and the demo with six, up to 8 workers. Oracle checks
are on. A fallback to the AST compiler fails the test. The AST compiler is not a
target of the example: plan stage R4 removes it, and it copies a reference argument
of a native function wrong (see `crates/weft-interp/tests/ref_to_copy_args.rs`).
Static checks use the default fact pipeline.

## Storage

| Archetype | Dense columns | Matching systems |
| --- | --- | --- |
| Moving | entity slot, Position, Velocity, Health | movement, damage, dead-entity collection |
| Still | entity slot, Position, Health | damage, dead-entity collection |

Each entity handle has a slot index and a `u32` generation. The slot records the
archetype and row. Despawn fills a hole with the last row and repairs that row's
slot. It then increments the generation and returns the slot to a free list.
A slot at the maximum generation is retired on despawn. Generations never wrap.

Adding Velocity moves a row from Still to Moving. Removing it moves the row back.
Position and Health survive the move. The handle does not change.

The schema is fixed. These two tables are the implementation of the queries.
There is no type-erased component registry, generic query DSL, change tracking,
plugin registration, or automatic system scheduler yet. Plain structs are copy
values, so components in this prototype must be plain data.

## API

The functions live in `ecs.wf`. For example, this body uses the ECS:

```weft
let w = world_new()
let buf = command_buffer()
let player = spawn(&w, Position(0, 0), Some(Velocity(2, 1)), 100)

handle Commands { fn defer(c) { buf.q.push(c); resume(()) } } in {
    integrate(&w)
    damage(&w, 1)
    defer(SetVelocity(player, None))
    collect_dead(&w)
}
flush(&w, buf)

assert position(&w, player) == Some(Position(2, 1))
assert valid(&w)
```

`frame(w, arena)` is this pattern with the four systems. Its row has `fail`, so a
caller handles `Fail`. `enqueue(&buf, c)` records a command with no handler.

`position` returns a copy of the component. `contains`, `position`, `despawn`,
and `set_velocity` validate the handle before indexing. Stale or out-of-range
handles return `false` or `None`.

Handles belong to the world that created them. This first version has no world
identity in a handle. Passing one to another world is outside the API contract.
Weft currently has no field privacy. Clients must treat slots, columns, the free
list, `reserve`, and row-removal functions as internal. `valid` checks their
invariants for tests and debugging. It is not a hot-path operation.
`apply_commands` is internal too: use `flush` with a buffer.

## Place rules

The key system signatures are:

```weft
fn integrate(w: &World) / mut(w.moving.positions[])
fn damage(w: &World, amount: i64) / mut(w.moving.health[], w.still.health[])
fn collect_dead(w: &World) / Commands
fn check_arena(w: &World, limit: i64) / fail
fn flush(w: &World, b: CommandBuffer) -> usize / mut(w.slots, w.free, w.moving, w.still)
```

Movement changes existing elements. A reference into the Position column remains
valid across it. Deferring a command also preserves component references: the
recording handler changes only the buffer. Flushing changes the table storage. A
component reference used after that barrier is rejected with W0301.

The integration tests cover the same rejection after spawn, despawn, migration and
flush. They also cover the effect and buffer errors in the next section: W0601,
W0302, W0602, W0702 and W0312. They require checker/spec agreement for the positive
program and each negative case. A conflicting pair of tasks must produce W0405.

`heal_moving` shows data parallelism in one column. It splits the Health column
with `split_mut` and gives each `fork` branch a unique slice. The parallel schedule
below shows parallelism across systems. The interpreter uses virtual workers.

Structural function signatures conservatively name both tables. A call can
invalidate more references than its particular runtime branch needs to. Keep
structural changes at explicit barriers.

## Commands

Commands are `Spawn`, `Despawn`, and `SetVelocity`. They run in FIFO order.
`flush` consumes the buffer. The result is the number of successful commands.
Stale entity commands are skipped. A queued spawn does not reserve or return a
handle before the flush.

### The `Commands` effect

```weft
effect Commands { fn defer(c: Command) }
```

A system that performs `defer` names `Commands` in its row. It does not name the
queue. The handler gives the meaning:

| Handler | Footprint | Result |
| --- | --- | --- |
| record: `buf.q.push(c)` | `mut(buf.q)` | Deferred. Component references stay valid. |
| count: `seen += 1` | `mut(seen)` | A dry run. No buffer and no structural change. |
| apply now: `flush` of one command | `mut(w.slots, w.free, w.moving, w.still)` | Rejected with W0312. |

The checker checks a perform as a call with the footprint of the handler. A
handler that applies each command at once changes the tables that the system
reads, so the call of the system is W0312. Thus the checker, not a convention,
keeps structural changes out of systems. A system without `Commands` in a
declared row cannot perform `defer` (W0702).

### The linear buffer

```weft
linear struct CommandBuffer { q: Vec<Command> }
    on abort = discard
```

A linear value must be consumed on every normal path. `flush` and `discard`
consume the buffer. So these are errors:

- A frame that records commands and does not flush them: W0601.
- A second flush of the same buffer: W0302.

A system can fail (`check_arena`). Then the frame aborts before the barrier. The
unwinder runs `discard`, and no deferred command is applied. Component writes
before the failure stay. A linear buffer with no `on abort` is rejected when it is
live across a call that can fail (W0602).

A flush itself is not a transaction. A runtime failure inside `flush` can leave
earlier commands applied. There is no rollback. Systems should collect structural
changes first, finish all component-reference uses, and then flush.

## Parallel schedule

`frame` runs the systems in sequence. `parallel_frame` runs the same systems in
two parallel stages and one barrier:

| Stage | Task | Writes | Reads |
| --- | --- | --- | --- |
| 1 | `move_rows` | `moving.positions[]` | `moving.velocities` |
| 1 | `damage_rows` | `moving.health[]` | |
| 1 | `damage_rows` | `still.health[]` | |
| 2 | `reap_task` | its own buffer | `moving.entities`, `moving.health`, `slots` |
| 2 | `reap_task` | its own buffer | `still.entities`, `still.health`, `slots` |
| 2 | `arena_rows` | | `moving.positions` |
| barrier | `flush` | `slots`, `free`, `moving`, `still` | the merged buffer |

Each stage is a `scope`. The end of a scope joins its tasks, so the stages do not
overlap. In a stage, no task writes what another task reads or writes. A Bevy-style
executor finds this at run time from the access sets of the systems. Weft finds it
at compile time from the effect rows. A schedule with a conflict does not compile.

### Queries are column arguments

A call reads each place that its reference arguments point into. So
`damage(w, 1)` reads all of `w`, also the Position column that `integrate(w)`
writes, and the two cannot run in one stage (W0405). The parallel systems take
the columns of their query: `move_rows(&w.moving.positions, &w.moving.velocities)`
reads only those two columns. The world systems of the sequential frame
(`integrate`, `damage`, `collect_dead`, `check_arena`) call the same column
systems.

### One buffer for each task

A handler runs on the stack of one task. A task cannot perform `defer` through the
handler of the frame (W0314). Two tasks cannot share one buffer either: each push
writes it (W0405). So `reap_task` installs a local `Commands` handler and returns
its own linear buffer. Bevy gives each system its own command queue for the same
reason. The frame merges the buffers in a fixed order (moving, then still) after
the joins. Thus the commands, the free list and the rows do not depend on the order
in which the tasks finish. A test compares `frame` and `parallel_frame` on a churn
workload after each of six frames.

If `arena_rows` fails, the join of its task fails, and the frame aborts before the
barrier. The unwinder discards the results of the reaper tasks and the merged
buffer (`on abort`). No command of the frame is applied.

### Rejected schedules

The integration tests check these errors:

| Schedule | Code |
| --- | --- |
| A reaper and the damage of its table in one stage | W0405 |
| `integrate(w)` and `damage(w, 1)` in one stage (whole-world arguments) | W0405 |
| A task that performs `defer` through the frame handler | W0314 |
| Two tasks that push to one buffer | W0405 |
| A task that reads Position while `integrate` runs | W0405 |

## Comparison controls

The optional Rust project uses Bevy ECS 0.20.1 and a direct Rust column loop:

```sh
cargo test --manifest-path examples/ecs/compare/Cargo.toml
cargo run --release --manifest-path examples/ecs/compare/Cargo.toml -- 64 10
# Larger native-only smoke measurement:
cargo run --release --manifest-path examples/ecs/compare/Cargo.toml -- 100000 100
```

Both must produce the same checksum as Weft for `64 10`: **12768**. Their unit test
checks empty, single-entity, odd-sized, and even-sized worlds, with zero, one, and
ten ticks. The expected checksum is computed independently:

`3*n*(n-1)/2 + 100*n - ticks*n + 3*ticks*ceil(n/2)`.

The Rust column control has the same component column layout and update order as
the Weft hot loop. It does not implement the handle allocator or command queue.
In the Weft demo, dead-entity collection and the arena check find nothing, so the
three programs compute the same state.
The Bevy control uses a single-threaded schedule with movement followed by damage.
Setup and schedule initialization are outside the timer. Each program reports one
elapsed sample. Bevy's schedule and change-tracking work remain in its sample.
These are smoke measurements, not statistically controlled benchmarks.

Do not compare those native timings to the Weft interpreter as a language speed
result. Native Weft code generation is needed for that comparison. This first
workload checks semantic agreement and gives a reproducible starting point.

Next workloads should exercise component churn (commands in each frame), cached
queries over many archetypes, and a multi-threaded Bevy schedule to compare with
`parallel_frame`. Keep storage policy, command visibility, workload, and final
state checks equivalent on both sides.

Sources:

- [Bevy queries and storage](https://docs.rs/bevy_ecs/latest/bevy_ecs/system/struct.Query.html)
- [Bevy deferred commands](https://docs.rs/bevy_ecs/latest/bevy_ecs/system/struct.Commands.html)
- [Weft place model](../../docs/adr/0003-place-model.md)
- [Weft modes and tasks](../../docs/adr/0006-modes-and-tasks.md)

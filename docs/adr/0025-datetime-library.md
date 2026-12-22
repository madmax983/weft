# ADR 0025: The datetime library (`std.time`)

Status: proposed. Date: 2026-12-22.

What Mark asked for: a datetime library as good as
[jiff](https://docs.rs/jiff/latest/jiff/) in the standard library, which plugs straight
into the simulator, so that a test can simulate the time. The rest of this ADR is a
proposal. Nothing is implemented. Section "Choices" lists what Mark
decided.

In this ADR, "simulation" is deterministic simulation testing. "Daylight saving" is the
change of the clocks. We do not write "DST", because it can mean both.

## Context

### What jiff does well

jiff is at 1.1.1 (1.0 is from 2026-11-15). Its design comes from Temporal, which is now a
part of JavaScript ([stage 4](https://www.igalia.com/2026/03/13/Temporal-Reaches-Stage-4.html),
March 2026). We take these ideas:

| Idea | Why |
| --- | --- |
| Different types for an instant, a civil date and an instant in a zone | "09:00 on 5 May" is not an instant until a zone is known. |
| A date with a zone keeps the zone, also in text (`2026-07-01T09:00+02:00[Europe/Paris]`) | An offset alone cannot say what "one day later" is. |
| A calendar span is not a number of seconds. A day is not always 24 hours. | Daylight saving makes days of 23 and 25 hours. |
| A default for the hour that does not exist and the hour that occurs twice, and a way to refuse them | Each program meets these two cases. Most programs do not know it. |
| Spans have no `==` | "60 minutes" and "1 hour" are the same time with different fields. |

### What jiff cannot do

`ZonedDateTime::now()` in jiff reads the clock of the machine. Its documentation describes
no way to replace that clock in a test. The local zone and the zone rules also come from
the machine. So a program with jiff has four inputs that a test does not control:

1. the wall clock;
2. the monotonic clock;
3. the local time zone;
4. the version of the time zone database.

In Weft, each of the four must come through an effect. Then `sim.run` replaces all of them,
and a failing seed replays on each machine.

The fourth input is real. The database had six releases in 2026 (`2026a` to `2026f`).
[2026f](https://www.iana.org/time-zones/releases/2026f) is from 27 October and cancels a
clock change in Cuba on 1 November. A test that reads the database of the machine can pass
on one laptop and fail on the next.

### What Weft has today

- `effect Clock { fn now() -> Duration, fn sleep(d: Duration) }`. `now()` is the time since
  the start of the run, or of the simulation. There is no wall clock and no date.
- `Duration` is an unsigned count of milliseconds. Its literals are `2.s` and `500.ms`.
- `sim.run` replaces the clock. The time moves when no task is ready, and at
  `sim.clock.advance(d)`.

This is a good start: time is already an effect, and the simulator already owns it.

## Decision

### 1. Arithmetic is pure. Only three questions are effects.

| Question | Effect |
| --- | --- |
| What time is it? | `clock` |
| Wait until then. | `clock` |
| Which rules does this zone have, and which zone is local? | `zones` |

All other functions have an empty row or only `fail`. So a signature shows if a function
can depend on the time of the machine:

```weft
fn is_late(o: Order, now: Timestamp) -> bool          // cannot read the clock
fn is_late_now(o: Order) -> bool / clock              // can
```

No function takes the local zone without a word. `Timestamp` has no `local()` shortcut.

### 2. The effects

```weft
effect Clock {
    fn now() -> Timestamp                 // the wall clock; it can go back
    fn elapsed() -> Duration              // since the start of the run; it never goes back
    fn sleep(d: Duration)                 // follows `elapsed`
    fn sleep_until(t: Timestamp)          // follows the wall clock
}

effect Zones {
    fn find(name: String) -> Option<TimeZone>
    fn local() -> TimeZone                // `Etc/Unknown` if the machine does not say
    fn version() -> String                // for example "2026f"
}
```

- **`Clock.now` changes its type.** Its meaning of today gets the name `elapsed`. A
  deadline uses `elapsed`, a date uses `now`. `with_timeout` follows `elapsed`, so a step
  of the wall clock does not end a timeout.
- **`sleep_until` is an operation, not a library loop.** Only the root handler knows when
  the wall clock steps. A loop over `sleep` would wake too late after a step forward.
- **`Zones` must be a standard effect.** We tested the alternative. A user effect cannot
  serve a program with tasks: a task cannot perform through a handler of another task
  (W0314). Only a root handler reaches each task.
- **`Zones` is not a part of `Clock`.** A dependency that prints a stored date in a zone
  needs no authority over time, and one that needs the time learns nothing about where the
  user is.
- `Zones` does not imply `Async`. `io` includes `Zones`.

A library can intercept both effects, as each standard effect. It cannot install a root
handler for them (W0801).

### 3. The types

| Type | Meaning | jiff |
| --- | --- | --- |
| `Timestamp` | An instant, in nanoseconds, years -9999 to 9999 | `Timestamp` |
| `Duration` | An exact, signed time in nanoseconds | `SignedDuration` |
| `Date`, `Time`, `DateTime` | Civil values with no zone | `civil::*` |
| `ZonedDateTime` | An instant and a zone | `ZonedDateTime` |
| `TimeZone` | The rules of one zone | `tz::TimeZone` |
| `Span` | Years, months, weeks, days and smaller units, each in its own field | `Span` |

- **One duration type.** Rust has an unsigned `Duration`, so jiff had to add a signed one.
  Weft can still change its own. With a signed type, `deadline - Clock.elapsed()` is a
  value and not a fault. A `sleep` or a `with_timeout` with a time of zero or less ends at
  once.
- **Each type is a copy value and can go to another task.** `ZonedDateTime` in jiff is not
  `Copy`, because it owns its zone. In Weft an `Rc` inside it would be worse: an `Rc`
  cannot cross to another thread. So `TimeZone` is a small handle to rules that the
  runtime keeps until the process ends. The names of the database limit their number. A
  fixed offset is in the handle itself. Rules in free text (`EST5EDT,M3.2.0,M11.1.0`) are
  not accepted, because a peer could then fill the memory.
- A new database gives new handles. A value keeps the rules that it was made with.
- No leap seconds. The CGPM voted on 15 October 2026 to
  [stop them](https://www.euronews.com/2026/10/16/global-timekeeping-rules-change-leap-second-scrapped-from-2027).
  The parser reads second 60 as 59, as jiff does.
- Only the Gregorian calendar, and no translated names of months. Third-party libraries can
  add them.

### 4. The rules of arithmetic

Exact units (`ns`, `us`, `ms`, `s`, `min`, `h`) make a `Duration`. Calendar units (`days`,
`weeks`, `months`, `years`) make a `Span`. So the type checker finds the usual mistake:

```weft
Clock.now() + 24.h            // correct: an instant plus an exact time
Clock.now() + 1.days          // type error: a day needs a zone
with_timeout(1.days) { .. }   // type error
meeting.add(1.days)           // correct: `meeting` is a ZonedDateTime
```

- `ZonedDateTime.add(span)` adds the calendar units to the civil date, finds the instant,
  and then adds the exact units. This is the rule of Temporal and of RFC 5545.
- A civil time that does not exist moves forward by the length of the gap. A civil time
  that occurs twice is the first one. This is the default of jiff. `to_zoned` has a
  parameter `on_conflict` with `Compatible`, `Earlier`, `Later` and `Reject`.
- A `Span` has no `==` and no `<`. `span.compare(other, relative_to: date)` compares two
  spans, because the answer depends on the date.
- `==` and `<` on `ZonedDateTime` compare the instants.

### 5. Errors

Weft has no `?` operator, and `fail` does its job. So a function that can fail has `/ fail`,
and each job has one function. A caller that wants a value writes a handler. This works
today:

```weft
handle Fail { fn fail(msg) { Err(msg) } } in Ok(Timestamp.parse(s))
```

| Function | Out of range or wrong text |
| --- | --- |
| Parse, make from numbers, calendar arithmetic | performs `fail` with a message that has the input and the reason |
| `+` and `-` on `Timestamp` and `Duration` | a fault, as an integer overflow today |
| `checked_add` on them, for input from outside | performs `fail` |

### 6. Text

- Default, for print and parse: RFC 3339, with the zone of RFC 9557 in brackets. Spans use
  ISO 8601 (`P1M2DT3H`). Printing and parsing give the same value back.
- If the offset and the zone in a text disagree, the parser refuses it. This occurs when a
  country changes its rules after the text was stored. A parameter can choose the offset or
  the zone.
- The date format of HTTP and of email, and `strftime` patterns.

### 7. The simulator

This is the part that no datetime library has. `sim.run` replaces all four inputs:

```weft
test "the 02:30 job runs once on the day with two 02:30" {
    let midnight = Timestamp.parse("2026-10-24T22:00:00Z")
    sim.run(seed: 7, start: midnight, zone: "Europe/Paris") {
        assert runs_of(daily_at(2, 30), during: 25.h) == 1
    }
}
```

- **Start.** `start` and `zone` can be left out. Then the seed picks them. Half of the picks
  are near a hard point: a clock change, 29 February, the end of a month or a year, year
  2038. The other half are uniform. A seed always gives the same pick, and a failure prints
  it.
- **Zone rules.** A simulation always uses the database that ships with the toolchain,
  never that of the machine. A failure prints its version.
- **Faults of the clock.** These are new functions in `sim.clock`:

| Function | What it does |
| --- | --- |
| `advance(d)` | Exists today. Both clocks jump by `d`. It is a stall: a task that slept for 1 s wakes late. To let time pass in order, a test uses `sleep(d)`. |
| `set_wall(t)` | The wall clock steps to `t`, also back. `elapsed` does not change. |
| `drift(ppm)` | The wall clock runs faster or slower than `elapsed`. |

- **Future rules.** `sim.zones.change(zone, rules)` changes the rules of a zone during a
  run. So a test can ask what happens to stored dates when a country changes its law.
- **One wrong clock among many nodes.** A handler of `Clock` inside a task gives that task
  its own clock. This works today, but only while the node has no tasks of its own
  (W0314). The full answer is a clock for each simulated node. It belongs to the simulated
  network, which has the nodes.
- **The explorer of ADR 0021.** The start and each fault are choices of a run, as the
  schedule is. So `sim.explore` can visit them.

### 8. Where the zone rules come from

The toolchain ships one version of the IANA database. A program that performs `Zones`
carries it. Other programs do not, and the effect row tells the compiler which is which.

A real run asks the operating system first, because it gets updates with no new build. The
version in the program is for machines with no database, for example Windows and small
containers. A simulation uses only the version of the toolchain (section 7).

A job of `xtask` makes the data file from an IANA release. We review the change of the
file as code.

### 9. How we build it

The library is Weft code. Only the lookup of rules in the database is native. We do not
wrap jiff: a wrapper reads the clock behind the back of the effect system, and it does not
work in a program that has no Rust.

We use jiff as the judge. The interpreter is in Rust, so a test can run both and compare:

- each day from year -9999 to 9999, for the civil calendar (a sample in CI: the
  interpreter is slow, and the full range has 7.3 million days);
- each clock change of each zone, one second before, at and after it;
- random spans on random dates, and random text for the parsers.

The civil calendar is also a good first library for the contracts of ADR 0021
(`of_days(to_days(d)) == d`). We tried it: the conversion takes 25 lines of Weft
of today. A run over 146 097 days (400 years) gives each date back.

## What the language and the library lack today

We tested each row on `main` (d35d82a8).

| # | Missing | What happens today | Needed for |
| --- | --- | --- | --- |
| L1 | **Private fields.** Inside a package, the fields and functions of a module are open to all other modules. A field cannot have `pub`. | Another module can write `d.y = 99`, or make `Date(77)` | Each type. Without it, month 13 can exist. |
| L2 | **Operators for a type.** | `a + b` on a struct is W0102. `a < b` on a struct **passes the checker and stops at run time**. | `Timestamp + Duration`, comparison |
| L3 | **A type with no `==`.** Each struct has `==` on its fields. | 60 minutes and 1 hour would be different, with no message | `Span` |
| L4 | **Strings.** There is `len`, `+`, `==` and interpolation. There is no way to read a character. | `s[0]` and `s.bytes()` are W0104 | All parsing |
| L5 | **Integer conversion.** | `i32` to `i64` is W0102, there is no `as`, and there is no `i128` | Fields smaller than `i64` |
| L6 | **More literal units, and units of a value.** | `2.min` and `n.s` are W0104 | Section 4 |
| L7 | **How a type prints.** | `Date { y: 2026, m: 12, d: 22 }` | `"{date}"` |
| L8 | **Constants.** | `const` is a syntax error | `Date.MAX`, tables, a date that the compiler checks |
| L9 | **More than one file in `std`.** There is only the prelude, and each check reads it. | | A module that costs nothing if it is not used |
| L10 | **Nanoseconds.** `Duration`, the timers and the virtual clock use milliseconds. | | Section 3 |
| L11 | **Default values of parameters** in Weft code. | W0103 | `on_conflict`, `start` |

L1 to L5, L7 and L8 are not about dates. Each standard library needs them. They should be
designs of their own.

We also found two bugs:

- **B1.** `fn due() -> bool / clock { true && Clock.now() > 0.s }` passes `weft check`, but
  `weft run` refuses the program ("the IR breaks a rule of the verifier: V16"). It occurs
  when an operation and a comparison on the right of `&&` are the result of a function,
  also with `Rand`. With `let r = ...` first, it runs. Code about deadlines has this form.
- **B2.** Two simulations that run at the same time share one virtual clock. If one calls
  `advance(30.s)`, the other can see it, and that depends on the seed of the outer run (5 of
  8 seeds). ADR 0010 promises that a simulation depends only on its own seed. Each
  simulation needs its own clock. The thread that works on the scheduler knows about this.

## Stages

| Stage | Work | Needs |
| --- | --- | --- |
| T0 | The interface of `Clock` and `Zones`, nanoseconds, signed `Duration`, a clock for each simulation. The Lean machine models `Clock.now` and `sleep`, so its proofs change too. | B2 |
| T1 | `Date`, `Time`, `DateTime`, `Timestamp`, `Span`, compared with jiff | L1 to L3, L5, L6, L9 |
| T2 | `TimeZone`, `ZonedDateTime`, the database | T1 |
| T3 | Print and parse | L4, L7 |
| T4 | `start`, `zone` and the faults of the clock in the simulator | T0, T2 |
| T5 | A clock for each node, and the choices of `sim.explore` | The simulated network, ADR 0021 |

T0 should come before the native runtime `std.rt` fixes its interface. The design says that
the interfaces of the standard effects change only with a language edition, so a later
change costs more. The other stages can wait for their place on the roadmap.

A stage is done when it agrees with jiff on the tests of section 9 and has tests that run in
the simulator.

## Choices

1. **Private fields (L1).** Decided by Mark on 2026-12-22: a field is private to its
   module unless it has `pub`, as in Rust. This is a new language rule, so some programs
   that pass today will need `pub`. It gets its own ADR, with the abstract places of
   ADR 0011.
2. **The zone rules in a real run (section 8).** Decided by Mark on 2026-12-22: the
   operating system first, then the version in the program. The other option was only the
   version in the program: each run is then the same everywhere, but a change of a law
   needs a new build.
3. **The start of a simulation (section 7).** Decided by Mark on 2026-12-22: the seed picks
   the start and the zone. The other option was a fixed start, as Go does (1 January 2000,
   UTC): simpler to read, but no test meets a clock change unless its author thinks of it.

## Options that we did not take

- **`now()` as a plain function**, as in jiff. The simulator could not replace it.
- **The database as a pure function**, with no `Zones` effect. The result would depend on
  the machine, and the row would not say so.
- **Zone rules through `Fs`.** Each function that prints a local date would get authority
  over all files.
- **Two duration types, or a separate type for monotonic instants.** `elapsed` gives a
  `Duration`, as `now` does today. A second type can come later if people mix them up.
- **One `Span` for all, also for timeouts**, as jiff recommends. Then a timeout of "one
  month" would have a type but no meaning.
- **A result type for each function.** Without `?`, each chain of calls would be a tower of
  `match`.

## Consequences

- `Clock.now` changes its type. 49 test and example programs of today name it. For most of
  them the change is the new name `elapsed`.
- Programs that use only `sleep`, `with_timeout` and `2.s` do not change.
- A test with no `start` can fail on a new seed because of
  the date alone. This is intended. The failure prints the start, so the author can pin it.
- The trust base gets the data of the zones and the native lookup. The tests against jiff
  cover the lookup. Nothing covers an error in the IANA data.
- A real run and a simulation can use different zone rules. `Zones.version()` in a log shows
  which.

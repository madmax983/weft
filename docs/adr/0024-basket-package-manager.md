# ADR 0024: `basket`, the package manager

Status: proposed. Date: 2026-12-22. Plan: `docs/plan/basket.md`.

What Mark asked for: a package manager and build tool for Weft, like `cargo`, with the
name `basket`. On 2026-12-23 Mark chose minimal version selection (section 3). The rest of
this ADR is a proposal. Section "Open choices" lists what Mark
still decides.

## Context

Weft has a start already. `weft check DIR` reads `weft.toml`, loads each dependency from a
path, and checks the authority that the project grants to it (W0901). `docs/design.md`
says that a JSON parser that asks for `Net` is rejected when the project loads it.

We ran the checker of today on small packages (`docs/plan/basket.md`, section 2). It does
these things that a package manager cannot live with:

1. **A dependency cannot have a dependency.** Only the manifest of the root is read. A
   package that uses its own dependency gets W0101.
2. **A foreign function gets past the authority check.** A dependency that declares
   `extern fn send(s: String) / log` passes with `authority = ["log"]`. Nothing can check
   the row of an `extern fn`, so C code can use the network behind `log`.
3. **A change of a body can break a caller.** See section 6.
4. **Code that the project never runs needs a grant.** One unused function with `/ net`,
   or one helper of a test, makes the whole package need `net`.

What we take from other tools:

| | What we take |
| --- | --- |
| [Go](https://go.dev/blog/supply-chain) | Minimal version selection. No code of a package runs when a tool fetches or builds it. A public log of hashes. |
| [Flix](https://doc.flix.dev/packages.html) | A grant also limits the dependencies of a dependency. The [effect lock file](https://2026.splashcon.org/details/oopsla-2026/120/Fighting-Supply-Chain-Attacks-with-Effect-Systems): an upgrade that uses more effects is stopped. The authors estimate that it would likely have prevented 48 of 51 known attacks. |
| Elm, [cargo-semver-checks](https://goals.rust-lang.org/2026/cargo-semver-checks.html) | A tool compares the two versions before a release. The second project cites a lower bound of 3 % for Rust releases that break SemVer by accident. |
| [Cargo](https://socket.dev/blog/rust-cargo-cooldowns) | The manifest, the commands, workspaces. A minimum age for a new release. |

## Decision

### 1. Two programs

| Program | Work | Network |
| --- | --- | --- |
| `basket` | Selects versions, fetches, writes the lock file, runs `weft` | Yes, only for `add`, `update`, `fetch` and `publish` |
| `weft` | Checks, runs, tests and later compiles the packages that are on disk | Never |

`weft check DIR` continues to work. It reads `weft.toml` and `weft.lock` and gives an
error if a package is not on disk. A path dependency needs no lock file. The loader moves from `crates/weft-cli/src/package.rs`
to its own crate, so both programs use one loader.

```bash
basket new app            # a new package
basket add mark/json      # adds it, and prints the effects that it needs
basket update json        # moves to a newer version, and prints the new effects
basket check | build | run | test
basket tree               # packages, versions, grants
basket why json net       # the derivation: who asked for it, who granted it
basket audit              # foreign code, open contracts, known problems
basket vendor             # copies all sources into the project
basket publish            # section 6
```

### 2. The manifest is still `weft.toml`

```toml
[package]
name = "mark/shop"          # owner/name
version = "1.4.0"
weft = "0.3"                # the oldest language version that it accepts
kind = "bin"

[dependencies.json]         # the name in the code: json.parse(...)
package = "mark/json"
version = "1.2"             # at least 1.2.0, and below 2.0.0
authority = []

[dependencies.http]
package = "weft/http"
version = "2.0"
authority = ["net", "clock"]

[dependencies.logger]
path = "../logger"          # as today
authority = ["log"]

[dev-dependencies.golden]   # visible only in test blocks
package = "mark/golden"
version = "0.3"
authority = ["fs"]
```

- The manifests of today stay valid. A name with no owner is fine for a package that is not
  published.
- The key of the table is the name in the code, so it must be an identifier. Today
  `[dependencies."a-b"]` is accepted, and no code can use it.
- A unit keeps its files as ADR 0015 says: `src/main.wf` or `src/lib.wf`, then
  `mod name` loads `name.wf` or `name/mod.wf`. A package can have both root files. Then
  the binary uses the library by the last part of the package name (`shop`).
- `[workspace] members = [...]` gives several packages one lock file.
- `gc` and `runtime` count only in the root, as today.
- The standard library is not a package. Its version is the version of the language.
- There are no optional features in the first version. The usual reason for a feature is
  code that some users do not want. Section 4 makes such code free: it needs no grant if
  the project does not use it. A large optional part is its own package.
- `[rust-dependencies]` is reserved for the Rust interop design (ADR 0023). Cargo
  resolves the crates of all packages in one run, and the root keeps the `Cargo.lock`.

### 3. Version selection: the smallest version that everyone accepts

Mark decided this on 2026-12-23. It is minimal version selection (MVS), as in Go. The other
choice was the newest release that fits, as in Cargo: fixes then arrive sooner, and so do
bad releases. Each manifest names the oldest version
that it accepts. The build uses the newest of these named versions, not the newest
release.

- A release changes nothing in a project until a person names it.
- The answer is unique, and there is no search. Cargo and most other tools solve a
  problem that is NP-complete in general.
- The rules are plain Datalog. So they fit the way that we specify the language:

```
need(P, V)   :- root(P, V).
need(Q, W)   :- need(P, V), requires(P, V, Q, W).
beaten(P, V) :- need(P, V), need(P, W), before(P, V, W).
pick(P, V)   :- need(P, V), !beaten(P, V).
build(P, V)  :- root(P, V).
build(Q, W)  :- build(P, V), requires(P, V, Q, _), pick(Q, W).
```

`P` is a package and its compatible line: `mark/json@1`, `mark/json@2`, and `mark/json@0.3`
for versions below 1.0. `before` is the version order, which the tool computes. The rules
go in `spec/basket.dl`. `basket why` prints the derivation, as `weft check --explain`
does. The production code is a small graph walk that must agree with the rules
(ADR 0002).

**Two lines can be in one build.** `mark/json@1` and `mark/json@2` are two packages. Their
types are different types. The diagnostic must then name the package and the version.
Today it says "expected `P`, found `P`".

**One package is one unit.** When two packages use `mark/json@1`, it is loaded once and its
types are the same. So the identity of a user effect (`json.Log` today) must use the
package line, not the name that one manifest gives to it.

**The cost.** A fix does not arrive by itself. `basket audit` reports a version with a
known problem, and `basket update` moves to a newer one. `basket add` and `basket update`
do not take a release younger than 7 days, unless the user gives `--now`.

### 4. Authority passes down and only gets smaller

A package can give its dependency only what it holds itself. The root holds everything.

```
gives(P, Q, E)  :- build(P, V), grant(P, V, Q, E).
gives(P, Q, F)  :- gives(P, Q, E), implies(E, F).
may(P, E)       :- root(P, _), power(E).
may(Q, E)       :- may(P, E), gives(P, Q, E).
excess(P, F, E) :- build(P, _), performs(P, F, E), !may(P, E).
```

`excess` is W0901. If `http` lets `url` use `log`, but the root did not give `log` to
`http`, then `url` cannot use it. The derivation shows which manifest must change.

Two packages can give different grants to a package that they share. It then holds the
union. A caller with a smaller grant stays safe: a function that calls `/ net` code has
`/ net` in its own row, and its own grant is checked.

**Changes to the check of today:**

- **`foreign` is a new word for `authority`.** A dependency that declares an `extern fn`,
  or that uses Rust (ADR 0023), needs it. The checker cannot look inside such code, so the
  grant means "I trust this code with everything". The effects that it states still need
  their own grants. It also passes down, so the root sees
  each package with foreign code. This closes hole 2 of the context.
- **Only code that the project can reach needs a grant.** `performs` holds for the
  functions that the root can reach through calls, function values, handler clauses and
  `on abort`. Code that is not reached cannot run. (Open choice 2.)
- **`async`, `fail` and `par` need no grant.** They touch nothing outside the program, and
  the caller sees them in the row.

**The limits.** The check is about the standard effects:

- A user effect of a dependency needs no grant, because the caller handles it. A caller
  that answers `Fetch` with a real request gives the network to the dependency.
- A dependency can call a function value that the caller gives to it. The effects of that
  value are the choice of the caller.
- Authority does not stop a wrong answer, an endless loop or too much memory.

### 5. No package runs code at build time

`basket` has no build scripts, no install hooks and no compiler plugins. To fetch, check
or build a package never runs the package.

- Generated code is made by the author, with a normal program, and is in the package.
- A C library is named in the manifest, not found by a script. Its form belongs to the
  native compiler (Phase 2).
- Rust crates have build scripts and procedural macros. They are the one exception, and
  only below a `foreign` grant. ADR 0023 decides how they run.

We can add a build step later. We cannot remove one when packages use it.

### 6. `basket publish` checks the version number

`basket publish` compares the package with its last release and refuses a version number
that is too small. For Weft, the interface is more than the types:

| Change of a `pub` item | Needs |
| --- | --- |
| A new effect in a row, a wider `mut` place, a new mode on a parameter | a new major version |
| A new name for a parameter (callers can write `f(a: 1)`) | a new major version |
| A new operation in an effect, a new variant in an enum, a new field in a struct | a new major version |
| A new `requires`, or a dropped `ensures` (ADR 0021) | a new major version |
| A smaller row, a dropped `requires`, a new item | a new minor version |
| Any other change of a body that keeps its summary | a new patch version |

**Signatures are not enough.** The checker also uses facts that it finds in the body of a
callee (its summary, `docs/ir.md` 6.7). We changed only a body, from one `spawn` of a
parameter `f` to two. The signature stayed `pub fn run(f: fn()) / async`. The caller
`x.run(|| n += 1)` then got W0405. So `basket publish` compares the summaries of the `pub`
functions too. A summary that can reject more callers needs a new major version, and the
message shows the fact that changed.

This is a rule for `basket`, not for the language. A later design can let a signature
state such facts. That would also let a caller be checked without the body.

### 7. The lock file

MVS gives the same versions again without a lock file. `weft.lock` is still useful,
because it records what a person accepted:

```toml
[[package]]
name = "weft/http"
version = "2.0.3"
source = "git+https://example.org/http"
sha256 = "..."                  # of the sorted list of its files and their hashes
needs = ["async", "clock", "net"]
foreign = false
```

- A build stops if the hash of a source is different.
- `needs` is the effect lock of Flix. `basket update` shows each new effect and does not
  write it without `--accept`. This also covers an effect that an old, wider grant already
  permits.
- Only the lock file of the root counts.

### 8. Packages are source, and each user checks them again

A package has its sources, its manifest and its license. It has no compiled code. `weft`
checks each package again, with the checker of the user. So the author of a package and
the registry are not trusted for memory safety or for effects. Foreign code is the
exception, and the `foreign` grant names it.

Proofs follow the same rule. A package can ship the evidence for its contracts
(ADR 0021, stage V9): Lean proofs, and the solver results. A contract of a dependency
counts as `proved` only when `basket` has run the check again. Else its level is `open`.

`basket test` runs the tests of the root only. Today `weft test` also runs the tests of
each dependency.

### 9. Where packages live

1. **First: paths and git.** `git = "URL"` with `version = "1.2"` uses the tag `v1.2.0`. No
   server is needed.
2. **Later: a registry.** A static index of files that any web server can hold, with a
   public log of the hashes, as Go has. A release cannot change. It can be withdrawn:
   `basket add` and `basket update` then skip it, and a build that names it still works.

Each published name has an owner: `mark/json`. So nobody can take the short name of
another project. Names are lower case, and two names that differ only in `-` and `_` are
the same name.

With git, a tag can move, and its date proves nothing. The lock file finds a tag that
moved after the first fetch. The first fetch and the 7 days need the registry.

## Open choices

Each one has a recommendation. The first is hard to change later.

1. **Where packages live first.** Recommended: git first, with `owner/name` from the
   start, and the registry when other people publish packages.
2. **Which code needs a grant.** Recommended: only the code that the project can reach. The
   design today says each function, also one that is not used.
3. **When.** Recommended: the `foreign` grant soon, because it closes a hole. The rest
   when Phase 2 starts. It needs no native compiler, but few people need it before that.

## Options that we did not take

- **`basket.toml`.** `weft` reads the manifest too, and the examples and the gate use
  `weft.toml`.
- **One program for all.** Then the checker would contain a network client.
- **A solver for versions** (PubGrub). It gives good errors for a problem that MVS does
  not have.
- **The smallest grant for a shared package**, as in Flix. A new dependency could then
  break a package that worked before.
- **Compiled packages.** A user would have to trust the author for memory safety.

## Consequences

- The loader, the names of dependencies and the effect identities change (stage B1).
  Sema and the checker then see more units, but the facts of a body keep their form.
- `spec/basket.dl` follows ADR 0002 (spec and code agree) and ADR 0020 (each mutant of a
  rule is killed or explained).
- An old package with an `extern fn` needs the `foreign` grant. That is a new error for a
  program that passes today.
- The result of a check depends on the bodies of the dependencies. So the key of a cached
  check has the hash of the package and of each package below it.
- If two language editions change the standard effects, packages of both editions cannot
  share those effects without a rule. The first new edition needs its own ADR.

# ADR 0027: Private fields and exported places

Status: accepted. Date: 2026-12-22.
Stage F1 (`pub` for each item and field, W0122) and stage F2 (exported places, W0123) are
built. Not built: documentation that shows which changes end references (section 3).

Mark decided the direction on 2026-12-22: a field of a struct is private to its module
unless it has `pub`, as in Rust, and so is each other item (function, type, effect and
module). He merged stage F1 on 2026-12-23.

## Context

A type often has a rule about its fields: a month is from 1 to 12, a balance is the sum of
a log. The type can keep this rule only if other code cannot write the fields. The
datetime library needs this first (ADR 0025, L1), and each other library needs it too.

What `pub` did on `main` before stage F1 (d35d82a8, each case tested):

| Item | Another module of the package | Another package |
| --- | --- | --- |
| Function or method with no `pub` | open | **refused** (W0101) |
| Effect with no `pub` | open | **refused** |
| Struct with no `pub` | open | open |
| Field: read, write, struct literal | open | open |
| `pub` on a field | a syntax error | a syntax error |

So with a dependency `d` that has `pub struct Date { m: i64 }`, a program can write
`a.m = 13` or make `d.Date(14)`, and `weft check` accepts it.

**Weft has a problem that Rust does not have.** A signature in Weft names places:
`pub fn hit(self) / mut(self.hits)`. If `hits` is private, the signature shows it. The field
is then a part of the interface: a new name for it breaks each caller. Rust has the same
problem in its [view types](https://goals.rust-lang.org/2026/view-types-experiment.html)
experiment, and there a view type in a public API is an error.

To write only `mut(self)` is not free. We tested the same caller with both signatures:

```weft
let r = a.first()    // a reference into the private field `log`
a.hit()              // changes the private field `hits`
print(r)
```

| Signatures | Result |
| --- | --- |
| `hit / mut(self.hits)`, `first -> &u64 in self.log[]` | accepted |
| `hit / mut(self)`, `first -> &u64 in self..` | W0301, a false error |

So privacy needs a way to name a place without its field. ADR 0011 has the idea. This ADR
takes it up and changes two parts.

## Decision

### 1. The rule

A field is visible in the module that declares its struct and in the modules inside that
module. With `pub`, it is visible everywhere.

```weft
mod time {
    pub struct Date { year: i64, month: i64, day: i64 }        // three private fields
    pub struct Limits { pub min: i64, pub max: i64 }           // open
}
```

The same rule holds for each function, method, type, effect and module. Today they are
private only to the package. If this stayed, a private function that makes a `Date` with
no check would be open to each other module of the package, and the module could not keep
its rule. A struct with no `pub` is then also closed to other packages. It is open today by
mistake.

Code that cannot see a field cannot:

- read it, write it or take a reference to it;
- make the struct with a literal or as a call (`Date(..)`), if one field is not visible;
- take the struct apart in a pattern, if one field is not visible;
- name the field in a signature.

Details:

- The payloads of an enum variant are as visible as the enum. An enum that must hide its
  form goes into a struct with a private field.
- A tuple has no private parts.
- `pub` on a field gives reading and writing. A type that wants only reading has a method.
- `on abort = f` works also if `f` is private. The type names it, not the caller.
- A `test` block sees what its module sees. So a test of the inside of a type goes in the
  module of the type.
- `==` and `print` work on the whole value as today, also from outside. ADR 0025 (L3, L7)
  asks for a way to change them for a type. That is a design of its own.

### 2. Exported places

A type can give a public name to a private place:

```weft
pub struct Acct {
    hits: u64,
    log: Vec<u64>,
    pub place counter = hits,
    pub place entries = log[],
}

impl Acct {
    pub fn hit(self) / mut(self.counter) { self.hits += 1 }
    pub fn first(self) -> &u64 in self.entries { &self.log[0] }
}
```

- An exported place is a name for signatures only: in `mut(..)` and after `in`. It is not a
  field. `a.counter` as a value is an error outside and inside the module.
- **A `pub` function names only what its callers can see**: `pub` fields, exported places,
  and the whole value (`mut(self)`, `in self..`). Else it is an error, and the message
  proposes the smallest exported place that fits, or `self`. W0701 proposes places by the
  same rule.
- Functions with no `pub` can name each field that they see.
- The callers of a `pub` item are the code that can see each module around it. For a
  library that is each package. For a binary the root module is the limit.
- The same rule holds for the operations of a `pub` effect.

### 3. What a caller may rely on

The interface of a type states three facts about its exported places. They stay the same
when the private fields change:

| Fact | How the type states it |
| --- | --- |
| Two exported places are separate | The default. The compiler checks it in the module of the type. |
| One is inside the other | `pub place first_entry in entries = ..`. The compiler checks it. |
| A change of an outer place ends references into an inner place | The compiler finds it from the private paths, and documentation shows it. It does this for each pair of names where one contains the other: the whole value, `pub` fields and exported places. |

The name after `in` can also be a `pub` field, because a caller can name it too. A place
inside a `pub` field must state that field.

If two exported places overlap and the type does not say so, the error is at the type, not at
a caller. `basket publish` (ADR 0024) treats a change of one of these facts as a change of the
interface.

### 4. How the checker sees it

Name resolution replaces each exported place with its real path, before the checker makes
facts. So the facts, `spec/weft.dl`, the verified core and the Lean proofs see only real
places, as today. **No rule of the specification changes.**

This is the first change to ADR 0011. It wanted an opaque step in the place algebra. With the
real path, the result for a caller is the same, because section 3 checks each fact in the
module of the type. It costs no proof work.

The second change is a correction. ADR 0011 gives an opaque step the stability of its *last*
real step. This is wrong for a path such as `box.*.name`: the last step is stable, but a new
box frees the memory. The real path has each step, so this case is right with no rule.

A diagnostic outside the module shows the exported name. If a place has no exported name, it
shows the type and the words "a private field". So an error message does not teach a name
that the reader cannot use.

### 5. What privacy is not

- **It is not a part of memory safety.** An accepted program has no undefined behavior with
  or without privacy. The proofs do not use it.
- **It is a part of correctness.** A type can state a rule about its fields, and contracts
  (ADR 0021) can then prove it once in the module of the type. Without privacy, each
  function of the program could break the rule.

## What breaks

We put the rule into the checker for a test, and ran it on the 9275 `.wf` files of this
repository (5 of them did not run, because of characters in their path):

| Rule | Files that would stop |
| --- | --- |
| Private fields | **1** (`rr13_a.wf`, a probe). It needs `pub` on two fields. |
| The same, if `Env` in the prelude did not get `pub` | 35 more. So `Env.fs`, `Env.net` and `Env.stdout` get `pub`. |
| Private functions | **0** of the 87 files that have modules |
| Private types and effects | **0** of the 87 (a search in the text, not a run of the checker) |
| Private modules | **2** of the 87 (`m1_ident.wf`, `rr11_c.wf`, probes; the same search). Each needs `pub` on an inner `mod`. |

The number is small because most files have one module. Real libraries will have more, so the
rule is cheap now and expensive later. The test did not look at private names in the
signatures of `pub` functions (section 2). It covered single files and three packages.

## Stages

| Stage | Work |
| --- | --- |
| F1 | `pub` on fields in the parser, the printer and the grammar. The check in field access, literals, calls of a struct and patterns. The same check for functions, methods, types, effects and modules. A new code with text for `weft explain`. `pub` on the fields of `Env`. |
| F2 | `pub place`, the rule for `pub` signatures, W0701, names in diagnostics. |

F1 alone lets a private field show in a public signature. That is as today, so F1 can ship
first. F2 must come before the first release of a library, because it changes signatures.

Tests for each stage: a bad and a clean program in `tests/programs`, and packages in
`tests/packages` for the case of another package. For F2, also: a type whose exported places
overlap, and a caller that is accepted only because of an exported place (the test above).

The rule is a check of names, as W0101 is. So it does not go into the Datalog
specification, and the steps of ADR 0002 for a new rule do not apply.

## Options that we did not take

- **Private names in public signatures**, as today. A new name for a private field would then
  break callers.
- **Only `mut(self)` in public signatures.** It gives false errors (the table above).
- **Find the exact places from the body**, and let the signature say only `mut(self)`. A
  change of a body could then break a caller with no change in the signature.
- **`pub(package)` and `pub(read)`.** Useful later. No program asks for them now.
- **Only fields private to the module**, and the package as the border for all other items.
  Mark chose one rule for all.
- **Opaque types that hide all fields or none.** Mark chose privacy for each field.

## Limits

- Exported places do not help two tasks. `a.hit()` and `a.push()` in two tasks give W0405
  also with exact places today, because passing `a` counts as a read of all of `a`. A
  signature has no way to say what a function reads.
- An exported place is one path. A function that changes two private fields names two
  places, or `self`.

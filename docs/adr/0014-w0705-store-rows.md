# ADR 0014: W0705 at each receiving position, at each depth

Status: accepted (plan stage R0z W0705X, decision of the user). Date: 2026-11-27.

## Context

A function type can state a row: `fn(u64) / Aux`. Before this decision, W0705
(`arg_effect_outside`) checked the row only at a call argument whose parameter type is
a function type. The rule counted each effect that the value performs, also an effect
that goes to a captured local handler.

Other places that get a function value were not checked: a part of a tuple, a payload
of an `Option`, an element of a `Vec`, a field of a struct, the result of a function, an
argument of an operation and a resume value. A callee that runs the value under its own
handler trusts the row of the declared type. A value with a smaller row than its effects
then runs under a handler that it does not expect. The run can free a place that the
callee still reads (stage O97B, design review 2, programs `p0a` to `p0j`, `s1` to
`s7`). Main rejected some of these programs only because of a false W0805.

The core IR types a value by the row of its first value: a join (`if`, a second write,
a second `push`, the instantiation of a generic call) keeps the first row. So the IR type
of a local is not a promise. Only a declared type is one.

## Decision

1. **Row performs only.** The row of a function type is a promise about what the value
   asks of the handlers where it runs. An item counts the row performs of its summary. A
   closure counts the row performs of its summary. A perform through a captured
   capability does not count: it goes to the handler where the closure is made, and
   W0313 checks that this handler is still there. A run of a captured value binds where
   the closure is made, so it does not count either. The existing W0705 at a call
   argument counts the same way.
2. **Each receiving position.** A receiving position is a function type with a row in a
   type that a declaration writes, and that gets a value:

   | Flow | Declared type |
   | --- | --- |
   | call argument | the declared parameter type of the callee |
   | `_0` of a function | the stated result type |
   | field of a struct literal, payload of a variant | the declared field or payload type |
   | write `s.f = v`, `fs[i] = v`, `*r = v` | the declared type of the field, or of the parameter that the place is in |
   | argument of a perform | the parameter type of the operation |
   | resume value | the result type of the operation |

3. **Each depth.** The check walks the declared type and the value together: tuples,
   enum payloads, struct fields, elements of a `Vec`, an array or a slice, the targets
   of references, `Box` and `Rc`.
4. **No promise.** A position of a type parameter of the declaration is no receiving
   position: the type argument that sema infers from another operand is not a promise
   (`pick<T>(c, a: T, b: T)`, `Vec.push<T>`, `W<T> { f: T }`). A `let` with a type is no
   receiving position: the IR does not keep it.
5. **Values of a caller.** A value of a parameter takes its row from the declared type of
   the parameter at the path of the value. The body finds the path through its copies
   (`let x = p.a; let y = x`). With no path, the value counts the rows of each function
   position of the parameter.
6. **Row bounds.** A parameter position with no row that gets to a receiving position
   gets a row bound: the effects that the row there allows. The summary keeps the bound
   (`Summary::row_bounds`, by parameter and path). A call checks its argument at the path
   against the bound, also through more calls. A bound with no path covers each function
   position of the argument. A closure that runs a parameter gives no bound, and a closure
   that gives a parameter to an operation gives no bound.
7. **Values that the checker does not know.** A value that the analysis does not know (a
   widened value, an unknown callee result) takes the row of the declared field that it
   comes from, if the copies of the body show one. Else it counts each effect of the
   program.

The spec has a new sink:

```
flow_effect_outside(P, K, E) :- fn_flow_effect(P, K, E), !flow_effect(P, K, E).
```

`arg_effect_outside` stays for a function type at the top of a call argument.

## Consequences

- New errors on faulty programs: a row lie at a deep position, at a result, at an
  operation argument and at a resume value.
- The cost, which the user decided: a clean program whose declared row is false but
  whose value never runs under a handler that it does not expect now gets W0705
  (`S { f: work }` with `f: fn(u64) / Aux` and no run).
- New acceptances: a value whose effects go to a captured local handler, and an
  inferred row of a type argument (main gave a false W0705 at `pick(false, calm, work)`).
- The old lowering checks the same positions at the top of each declared type, for the
  values that it knows (the closures of the body, the items, the row of the type).
- A value that the checker does not know counts each effect. A value that leaves the
  analysis (more than `FNS_MAX` items in one value: 1024 after plan stage R0z WIDEN32, 32
  before) gets W0705 at a receiving position whose
  row does not have each effect.

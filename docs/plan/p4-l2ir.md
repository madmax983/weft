# Track P stage P4: L2-IR (design)

The row of plan track P (`docs/plan/core-ir.md`, section 6): "The embedding of
`ir §9.1` with the two-node call; `facts(ir) == link_facts(embed(ir))` for the B1
relations, with versions. Exit: `proofs/verify-all.sh`; the hypotheses `facts_ok`,
`bound_before_use`, `no_gen_kill` become lemmas for the fragment."

## What exists

- L2 (`proofs/link/src/dataflow_link.rs`) proves `thm_w0301_no_ub` on a B1 CFG. The
  facts of the checker are spec functions of the CFG (`binds`, `uses`,
  `invalidated_at`, the static groups `g`). The theorem has three hypotheses on the
  facts: `facts_ok`, `bound_before_use` and (for exactness) `no_gen_kill`.
- Today only tests check the hypotheses: `crates/weft-check/tests/hypotheses.rs` runs
  the Datalog lints of `proofs/link/lints/` on the clean bodies of the corpus.
- P2 put the reference rules of the templates into verified code
  (`weft_verified::factgen`). P3 checks the IR rules V1 to V12 with verified code on a
  mirror of each body (translation validation: unverified glue builds the mirror,
  verified code checks it, and its postcondition is exact).

## The approach: translation validation of the facts

P4 takes the approach of P3. The fact generator is about 47 000 lines of unverified
code, so a proof that it gives the B1 facts for each program is not practical. A
verified check proves the result for each body that the checker sees:

1. **The mirror** (`weft_verified::ir_embed`, exec types). A small CFG: one node for
   each fact node of a component, with the `cfg_edge` successors, and one
   instruction from the table of `ir §9.1`:

   | Mirror | Source | B1 |
   | --- | --- | --- |
   | `Borrow { dst, x }` | `dst = &x`, `x` a local with no reference | `Borrow` |
   | `Child { dst, src, label }` | `dst = &(*src).f[i]` | `Child` |
   | `Copy { dst, src }` | `dst = copy src`, the `Ret` of a call that returns an argument | `Copy` |
   | `Read { src }`, `Write { src }` | a read or a write of a scalar through `src` | `Read`, `Write` |
   | `Call { args }` | the `Main` node of a call; `is_mut` from `muts` | `Call { args, ret: None }` |
   | `Nop` | a node that touches no reference of the fragment | `Call { args: [], ret: None }` |

   The two-node call of `ir §9.1`: the `Main` node never binds, and the `Ret` node is a
   `Copy` or a `Child`. A `Call` with no arguments touches nothing (B1: a callee
   touches only what it reaches from its mutable arguments), so `Nop` needs no new B1
   instruction.

   The mirror also has the facts of the body for the reference variables of the
   fragment: `rebound_at`, `uses`, `mutates_at` (as groups) and the one place of each
   variable (`points_into`, as a group).

2. **The check** (`weft_verified::ir_embed::embed_errors`, verified). Its result is
   empty exactly when `spec_embed_ok` holds:
   - the facts are the facts of the instructions: `rebound_at(v, n)` iff the
     instruction at `n` binds `v`; `uses(v, n)` iff it uses `v`; the groups of
     `mutates_at(n, _)` are the groups of the mutable arguments of a `Call`;
   - the groups are the groups of the bindings (`instr_groups_ok` on the mirror);
   - `no_gen_kill`: no node binds a variable and also mutates a group that
     invalidates it (true by the two-node call, but checked);
   - `bound_before_use`: the check computes `unb` (the nodes where a variable can be
     unbound: from the entry, along the edges of nodes that do not bind it) and finds
     no use there.

3. **The link** (`proofs/link/src/embed_link.rs`, new). `spec_embed(m) -> Cfg` maps
   the mirror to a B1 CFG. Lemmas: `spec_embed_ok(m)` implies `facts_ok`,
   `bound_before_use` (with the `unb` of the check) and `no_gen_kill` on
   `spec_embed(m)`, and the checker facts of the mirror are the spec facts of
   `spec_embed(m)`. Then `thm_ir_w0301_no_ub`: if the check passes and W0301 accepts
   the body, no run of `spec_embed(m)` has UB.

4. **The glue** (`weft_sema`, unverified). For each body of the fragment, build the
   mirror from the IR statements of the fact nodes (`NodeKey`) and from the facts,
   and run the check. A body is in the fragment if each fact node maps to a mirror
   instruction and each place of a reference variable maps to a group.
   `crates/weft-sema/tests/embed.rs` runs it on the corpus: each body in the fragment
   passes, and the test prints the coverage (bodies in the fragment, of all bodies).

## Groups

A B1 group is a root local and a path of labels. `gsteps` gives its weft steps: label
`l` is `.l[]` (the field that holds the elements, then the elements). A fact place maps
to a group when its steps are pairs (`Field { id }`, `Elem`); a place whose first step
is `Elem` (the elements of a collection local, such as `v[]`) maps to label 0 first.
A root is either a collection or a struct, so label 0 of a collection does not meet a
field 0. Lemma `lemma_grp_invalidates` (L1) gives rule 3 on these groups.

## Versions

With P1 each new value of a whole `&T` local is a variable of its own. A B1 `Var` is
one fact variable (one version). A use of a local at a node uses the versions that
reach it, so the mirror has one `uses` for each of them. The `rebound_at` of an old
version at a new definition is a kill in the facts but not a binding of the old version
in B1: the check treats the node as a binding of the new version and as an end of the
old one. Part 1 leaves bodies with more than one version of a local out of the
fragment; part 2 adds the end of a version (the `unb` of L2 covers it).

## Parts

- **Part 1:** the mirror, `embed_errors` with its exact postcondition, the link lemmas
  and `thm_ir_w0301_no_ub`, the vacuity examples and the mutation rows. No glue.
- **Part 2:** the glue in sema and the corpus test with the coverage. The end of a
  version moved to part 3.
- **Part 3:** a larger fragment: parameters and the end of a version (done), closure and
  clause bodies as bodies of their own (done), frees (needs B1+ of P5), closure values as
  call arguments (needs P8).

## Part 2 as built

`weft_sema::factgen::embed::mirror` builds the mirror of a component. A node that
binds a reference gets its instruction from its IR statement (`NodeKey`):

| IR statement | Mirror |
| --- | --- |
| the entry node, for a reference parameter | `Borrow` of the root of its place (part 3: bound in the start state, see below) |
| `dst = &x`, `x` a local | `Borrow` of the root of `x` |
| `dst = &(*s)[i]` | `Child { src: s, label: 0 }` |
| `dst = &(*s).f[i]` | `Child { src: s, label: f }` |
| `dst = copy s`, `dst = move s` | `Copy` |

Each other node is the `Main` node of a call: its arguments are the variables that
the facts use there, and `is_mut` is true when `mutates_at` names the place of the
argument. A node that mutates a place above a reference, with no used reference to
that place, is out of the fragment (B1 cannot state the change).

`crates/weft-check/tests/embed.rs` runs it on the corpus with `gen` from
`invalidated_at` of the Datalog spec. Result: 1023 of 2852 components are in the
fragment, 253 of them with references, and each one passes `embed_errors`. The test
also changes each mirror with references (a false binding, a dropped use) and the
check finds each change. The reasons out of the fragment, with the count:

| Reason | Components |
| --- | --- |
| closures, clauses or handled bodies (part 3) | 1213 |
| a place that is not a group path (a field with no elements, a variant) | 258 |
| a reference with more than one place (a join) | 103 |
| a binding that is not in the fragment, or not a statement (the `Ret` node of a call) | 101 |
| a node that binds two references (two reference parameters) | 50 |
| a borrow that is not in the fragment (`&v[i]` of a local) | 45 |
| a node of another body (a copy of a callee) | 37 |
| a change of a place with no reference to it | 20 |
| other | 2 |

Versions: the `rebound_at` of an old version at the definition of a new one is a kill
of a variable that the instruction does not bind, so a body with two versions of a
local is out of the fragment ("a node that binds two references" or a failed check).
The end of a version stays for part 3.

No call in the fragment has a mutable argument above the group of a reference: the
corpus changes places through effects (`mut(w.entities)`), not through `&mut`
arguments. Rule 3 at a call is proved, but the corpus does not reach it yet.

## Part 3 as built (first step)

- **Parameters.** `EmbedBody::params` are the reference parameters. B1 binds them in the
  start state (`embed_ss0`), so a body with more than one reference parameter is in the
  fragment. The check needs no edge into node 0 (the fact generator makes the entry node
  `n0` with no predecessor). The glue takes as parameters the kills at the entry node
  whose local is a parameter of the body; another kill there is out of the fragment.
- **The end of a version.** `spec_facts_ok` no longer needs each checker kill to be a
  binding. A kill of a variable that the instruction does not bind is an end
  (`spec_ends`): `spec_bound_ok` makes `unb` hold at that node, so no node uses the old
  version before a new binding. The checker can then stop its fixpoint there:
  `lemma_embed_lfp` proves that the B1 fixpoint is in the checker fixpoint or in `unb`.
  The glue gives a binding statement the version whose group fits the instruction; each
  other kill must be a version of a local with more than one version.
  A node that uses two versions of one local (a join of paths) is out of the fragment:
  B1 has one variable for each use, and the old version can be unbound on one path.
- Link 359 verified; mutations e4 and e5 caught. Corpus 253 has the versions of a
  reference local in a body with reference parameters; the test needs at least 2
  components with an end. Coverage: 1057 of 2880 components (278 with references).

The rest of part 3: places that are not group paths (a field with no elements, 259),
joins (103), `&v[i]` of a local (60, B1 has no borrow of a path), the `Ret` node of a
call, and closures, clauses and handled bodies (1225).

## Part 3 as built (second step): closure and clause bodies

The facts of a component have an island for each closure body and each
clause body: an entry node (`closure entry`, `clause entry`) with no
predecessor, where the parameters and the captures (or the continuation)
bind, and the nodes of the body after it. No edge goes from the entry body
into an island: a run of the closure in the maker (and a `perform` of a
clause) is a node of the maker that uses the captured references. That is the
B2 form: an invoke is a call whose arguments are the captured references
(`lemma_perform_is_call`).

So `weft_sema::factgen::embed::mirrors` gives one mirror for each body of a
component: the entry body (with the handled bodies that splice into it),
each closure body and each clause body. For each entry, the island is the
set of nodes that the entry reaches. The rules of the glue:

- Two entries that reach one node, or an edge from one island into another,
  put the whole component out of the fragment.
- A node that no entry reaches is left out, with its edges. A B1 run starts
  at the entry, so it never reaches such a node. In the corpus these are the
  `handle landing` nodes (405 components). They have no predecessor in the
  facts.
- The entry of an island has no statement. Its kills are bound at the start
  (`EmbedBody::params`).
- A captured reference of the maker that the island uses and never binds is
  a parameter too. The glue asks for a use of it in another body of the
  component (the run). Else the body is out ("a captured reference with no use
  at a run").
- A statement of a node can be in another body (a handled body or a clause
  inside a closure). The glue reads the statement from the body of its
  `NodeKey`, and it maps an upvar local to its site local
  (`alpha::owner_local`) for the variables and the roots.
- The groups are computed for each island, from the variables that its facts
  touch. A variable with two places stops only the islands that touch it.

Result: 1525 of 2880 components have each body in the fragment (was 1057),
and 2984 of 4931 bodies are in it, 1422 of them closure or clause bodies, 740
with references. Each one passes `embed_errors`. The mutations: 326 false
ends, 681 dropped uses and 72 dropped invalidations of rule 3 at a call, each
one found. Rule 3 at a call is now exercised by the corpus (the closures and
clauses change places through their mutable captures).

The reasons out of the fragment, by body:

| Reason | Bodies |
| --- | --- |
| a place that is not a group path (a field with no elements, a variant) | 488 |
| a borrow that is not in the fragment (`&v[i]` of a local, `&s.f`) | 410 |
| a reference with more than one place (a join) | 370 |
| a binding that is not in the fragment (the `Ret` node of a call) | 364 |
| a kill that is not a binding or the end of a version | 247 |
| a change of a place with no reference to it | 63 |
| two entries that reach one node | 8 (components) |
| other | 6 |

Gap 2 (the call result) as built: the `Ret` node of a call is now in the fragment
(`EmbedInstr::CallRet` and `EmbedInstr::Ret`, `docs/ir.md` 9.1). Most of the 364 bodies of
the row "a binding that is not in the fragment" have another statement (an `Rvalue` that
is not a borrow or a copy), so they stay out. Result: 1569 of 2880 components and 3039 of
4931 bodies (1429 closure or clause bodies, 795 with references); each one passes. The
mutations: 377 false ends, 736 dropped uses and 101 dropped invalidations, each one found.
The reasons now:

| Reason | Bodies |
| --- | --- |
| a place that is not a group path | 488 |
| a borrow that is not in the fragment | 414 |
| a binding that is not in the fragment (not a borrow, a copy or a call result) | 379 |
| a reference with more than one place (a join) | 370 |
| a kill that is not a binding or the end of a version | 158 |
| a result with no argument above it | 44 |
| a change of a place with no reference to it | 34 |
| two entries that reach one node | 8 (components) |
| other | 6 |

The proof of an island is modular, as for the parameters of a function: it
holds for each run of the body that starts with live captured references in
their groups. The maker gives that: its run node uses the captured
references, and W0301 there accepts only valid ones. The summary of the
body (the `is_mut` flags of the captured references at the run node) stays a
tested hypothesis (`ir §9.8`, gap 6). A closure value that leaves the maker (a
call argument, a stored value) is B2's gap 2: the island proof still holds,
but no maker node runs it.

## Part 3 as built (third step): a reference with more than one place

The checker gives a reference a set of places (`points_into`), for example after a
join of two borrows of different locals, or for a captured reference that can point
into one of two places of the maker. B1 gives each reference one group, and its join
drops a reference with two different groups. So these bodies were out of the fragment
("a reference with more than one place", 370 bodies).

**The model (B1m, `proofs/borrowing/src/multi.rs`).** The checker state `MState` gives
each valid reference a set of possible groups (a may-point-to set). A call kills a
reference if a mutable argument, with one of its possible groups, has one of the
possible groups of the reference as a strict child (`killed_m`). A free of `x` kills a
reference if one of its possible groups has the root `x`. A binding gives the set of the
source (`child_set` for a `Child`). The edge rule is `sub_m`: the successor keeps some of
the references, each with the same or more groups. The proof does not repeat B1: a B1
state `ss` selects an `MState` (`sel`) if it gives each reference one group of its set.
`lemma_sel_post` is static: if `ss` selects `ms` and B1m accepts the instruction, then
B1 accepts it in `ss`, and the B1 state after it selects the B1m state after it. Along a
run the selected B1 states follow the bindings of the run, so `lemma_preserve` and
`lemma_no_ub` of the base proof give `cfg_soundness_m`. Closure values (B2) and the
returned reference of a call are in B1m too. `multi_examples.rs`: B1m accepts a join of
`&a` and `&b` that B1 rejects with each annotation, rejects the join with a free of `b`
before the read, a run of the rejected program has UB, and a run of the accepted one
meets each hypothesis of `cfg_soundness_m`.

**L2-multi (`proofs/link/src/multi_link.rs`).** The facts with a static map of group
sets `g: Map<Var, Set<Group>>`: `invalidated_at_m` (rule 3 on some pair of groups; a
free on some group), `instr_groups_ok_m` (the static set of a binding includes each
group that the instruction can give), `w0301_ok_m`, `bound_before_use_m` (the start state
holds a parameter with groups among its static groups). `thm_lfp_annotation_checks_m`:
the annotation that keeps each valid reference with its whole static set passes
`cfg_check_m`. `thm_w0301_no_ub_m`: no run has UB, from each start state with a B1
state that selects the start state of the checker. The single-group L2 stays as it was.
`examples.rs`: `ex_join_single_facts_fail` (no single-group map fits the join) and
`ex_join_multi_hypotheses` (the join meets each hypothesis of `thm_w0301_no_ub_m`).

**The check (`ir_embed`).** `EmbedBody::groups` is `Vec<Vec<EmbedGroup>>`: the possible
groups of each variable. `spec_group_ok`: the set of a `Borrow` or a `BorrowPath` has
the group that it gives (`spec_has`); the set of a `Child` (or a `Copy`) has each group
of the source with the label (or as it is). `spec_invalidates`: some group of a mutable
argument is above some group of the variable (`spec_inv_set`, `spec_set_below`), or some
group has the root of a free. A `CallRet` needs each group of the argument set to be at
least `up` long (`spec_anchor_ok`), and the set of the `Ret` node has the group of each
anchor plus the path (`spec_result_ok`). Each reference parameter has at least one group.
The exec code: `has_group`, `all_in`, `set_below`, `inv_group`, `inv_set`, `anchor_ok`,
`result_ok`, `params_ok`. `embed_link` maps the sets to B1 group sets (`embed_gset`,
`embed_cgroups` for the captures of a closure value) and proves the hypotheses of
L2-multi for all the instructions of the mirror. `thm_ir_w0301_no_ub` and
`thm_ir_w0301_no_ub_checked` now take a start state `ss0` with `sel(ss0, embed_ms0(b))`
(each reference parameter in one of its groups).

**The model after the merge with main.** B1m and L2-multi have the instructions that main
added to B1 and L2-clo: `BorrowPath`, `CopyClo`, `CallClo` (`hcall_sets`: the sets of the
arguments and the captured sets of the closure arguments), and a call with a result. The
result of a call anchors in each group of the argument set (`anchor_set`); `ret_ok_m`
needs the call not to kill the anchor set. L2-multi is now L2-clo with sets: a map
`g: Map<Var, Set<Group>>` and the captures `CSets`.

**The glue.** `groups` gives each variable the group of each of its places. A
binding statement binds the version whose set has each group of the instruction. A
call argument is mutable if `mutates_at` names one of its places; if only some of its
places change, each variable below one of its groups must be invalidated there. The
anchor of a call result is the common prefix of the argument groups. A join: the
versions of a local that one node uses together are merged into one variable
(`joined_versions`, a union of versions); the merge is out of the fragment if the checker
facts of the merged variable do not pass (`accepts`, `embed_errors`).

Result: 4064 of 5299 bodies in the fragment, 2027 of 3026 components; 100 bodies with a
reference with more than one place, and each body passes. 30 of 30 dropped groups of a
binding found (a group that a `Borrow`, `BorrowPath`, `Child` or `Copy` gives, removed
from a set with more than one group); the other mutations of the test are all found.
`weft check --proof-coverage` on the corpus: the borrowing certificate covers 3901 of 5610 bodies (main had 3814); 3750 bodies and 1750 functions have the borrowing and the effects proof (main had 3666 and 1738); 0 disagreements. The ratchet in
`crates/weft-check/tests/proof_coverage.rs` has the new numbers.

| Reason (bodies out of the fragment) | Bodies |
| --- | --- |
| a kill that is not a binding or the end of a version | 338 |
| a place that is not a group path | 215 |
| a binding that is not in the fragment | 212 |
| a change of a place with no reference to it | 157 |
| a borrow that is not in the fragment | 106 |
| a result with no argument above it | 70 |
| locals that differ at a join | 25 |
| a closure value that captures a reference with more places | 9 |
| a join of versions that the checker facts of the joined variable do not accept | 7 |

Link 1100 verified, borrowing 338, weft-verified 504. Mutation rows: borrowing `b1ma`,
`b1mb`, `b1mc`; link `e6` to `e9` (and `e1`, `e7`, `p1`, `r2` and `v1` follow the group sets). All 27 borrowing and 117 link mutations are caught.

## Limits

- The check proves the facts of the fragment, not the fragment rule of the glue: a
  body that the glue leaves out has no proof (the coverage number shows how many).
- At a call the glue takes the B1 arguments from the facts (`uses`, `mutates_at`).
  The check proves that the facts agree with that B1 call, not that the call has the
  effects of its callee. The effects of a callee are the job of the summaries (E1 to
  E5).
- The other rules of `invalidated_at` (frees, wildcard places, lent places) are not in
  B1; a body with them is out of the fragment until P5.
- `ret_ok` (the anchor group of a returned reference is not killed by the call) is a
  lemma for a mirror that passes the check (gap 2, `lemma_anchor_not_killed`); B1 anchors
  the result at an ancestor of the argument, so the `in` form (ADR 0005) is covered. The
  glue takes the root of the argument as the anchor; the check does not prove that the
  callee resolves the result from there.

## Part 3 as built (third step): fields and borrows of a path

The largest reason out of the fragment was "a place that is not a group path"
(488 bodies): a place with a field step that no element step follows (`world.entities`,
`p.a`), a variant payload, or a field before a pair of steps. The second was "a borrow
that is not in the fragment" (410 bodies): `&v[i]` of a local, `&*s`, `&(*env.k)` in a
closure body, `&x.f[i]`.

**Groups (B1 with the layout of B3).** The group of a place is its root and one label
for each step into a child group: an unstable `Elem` (the elements of a collection) or
an unstable `Deref` (a `Box`). The label names the segment of the place from the start
of the parent group to that step (the inline steps and the step), with one label for
each kind of segment in the component. An inline step (a field, an element of an array,
a variant payload) adds no label. A wildcard step and a side of a split stay out of the
fragment.

The proof of this view is `proofs/borrowing/src/erase.rs`. B3 (`layout.rs`) has
interior pointers (an allocation and an inline path) and places with inline steps. The
B1 view of a B3 program erases the inline path of each pointer: `Field` and `Variant`
are a `Copy`, `Read` and `Write` are a `Call` with an immutable or a mutable argument.
`lemma_erase_step`: each B3 step is a B1 step of the erased instruction (the B3 footprint
of a callee is inside the B1 footprint). `layout_cfg_no_uaf`: if the B1 checker accepts
the erased CFG, no run of the B3 CFG goes through a pointer whose allocation is gone.
So the B1 CFG theorem holds for B3 places, for the use after free. Type confusion (a
read through a variant that is not active) is outside the B1 view:
`erase_examples.rs` has such a run, which the B1 checker of the erased CFG accepts. The
B3 rule (`Variant` is unstable) rejects it, and the Weft facts follow the B3 rule
(`unstable(P)` for a variant step), so the checker kills more than B1 there, which the
check allows.

**Borrows of a path.** B1 has `Instr::BorrowPath { dst, x, path }` (`model.rs`,
`soundness.rs`, `progress.rs`, `path_examples.rs`): `dst = &x.p` through the child
groups `path` with runtime-chosen indices, a safe abort when no element is there. The
mirror has `EmbedInstr::BorrowPath` (spec, exec and the tests of `ir_embed`; `embed`
maps it to the B1 instruction, and `instr_groups_ok_l` and `locals_ok` have it). The
glue gives each borrow its instruction from the steps of the borrowed place, after
`through_captures` maps `(*env.k)` in a closure body to the captured variable of the
maker (a `ByMove` capture of a reference, or a `ByRef` capture):

| IR statement | Steps into child groups | Mirror |
| --- | --- | --- |
| `dst = &x.p`, `x` a local | none (`&x`, `&x.f`) | `Borrow` |
| `dst = &x.p`, `x` a local | one or more (`&v[i]`, `&x.f[i]`) | `BorrowPath` |
| `dst = &(*s).p` | none (`&*s`, `&(*s).f`, `&(*s).V`) | `Copy` |
| `dst = &(*s).p` | one (`&(*s)[i]`, `&(*s).f.g[i]`) | `Child` |

The place of the bound variable must be the place of the source plus the steps of the
projections, and the groups must fit, or the binding is not in the fragment. A call
with a mutable argument at an inline part (a field) whose group is above the group of
a reference into another part is out of the fragment ("a change of a part above a
reference into another part"): B1 changes the whole allocation, and the checker
compares the places. No body of the corpus has it.

Result (`crates/weft-check/tests/embed.rs`):

| | Before | After |
| --- | --- | --- |
| components with each body in the fragment | 1525 of 2880 | 1712 of 2880 |
| bodies in the fragment | 2984 of 4931 | 3364 of 4931 |
| closure or clause bodies in it | 1422 | 1632 |
| bodies with references | 740 | 1120 |
| false ends found | 326 of 326 | 513 of 513 |
| dropped uses found | 681 of 681 | 1057 of 1057 |
| dropped invalidations found | 72 of 72 | 196 of 196 |
| bent paths of a `BorrowPath` found | — | 78 of 78 |

Each body in the fragment passes `embed_errors`. The first three reasons below were
behind the place reasons before, so they grew.

After the merge with main (P5 part 3 and gap 2; the corpus has 2905 components and 5006
bodies), main alone gives 1555 of 2905 components and 3030 of 5006 bodies. With this
step:

| | Count |
| --- | --- |
| components with each body in the fragment | 1760 of 2905 |
| bodies in the fragment | 3445 of 5006 |
| closure or clause bodies in it | 1663 |
| bodies with references | 1214 |
| false ends found | 581 of 581 |
| dropped uses found | 1148 of 1148 |
| dropped invalidations found | 512 of 512 |
| bent paths of a `BorrowPath` found | 92 of 92 |
| kept freed locals found | 2382 of 2382 |

The reasons out of the fragment, by body, after the merge:

| Reason | Bodies |
| --- | --- |
| a binding that is not in the fragment | 528 |
| a reference with more than one place (a join) | 373 |
| a kill that is not a binding or the end of a version | 262 |
| a change of a place with no reference to it | 118 |
| a place that is not a group path (a wildcard, a side of a split) | 104 |
| a borrow that is not in the fragment (`&r` of a reference local, `&v[]`, a field of a struct that holds a reference) | 75 |
| a result with no argument above it | 64 |
| locals that differ at a join | 25 |
| other | 12 (+ 8 components: two entries that reach one node) |

Borrowing 217 verified (`b1pa`, `b3c`, `b3d`), link 419 (`p1`, `p2`), weft-verified
195.

## Glue encodings with the existing instructions (borrowing fragment, 2026-12-05)

The arguments are in `docs/plan/core-ir.md` section 6 ("Borrowing fragment: glue
encodings with the existing instructions as built"). No verified code changes. The
glue (`factgen::embed`) now gives: the end of any variable that no node reads before a
new binding (`ends_unread`); the `W` variable of a variant test as a borrow of the
variant place; the scope capability as a `Borrow` of its local, with new `Alloc` and
`Free` nodes around the scope (`scope_frame`); copies of one variable (an aggregate
with one operand that holds references, `copy x.f`, `x.f = t`, `&(*x.f).g`); a new
mutable reference before a call that changes a local in place (`temp_borrow`); `Kept`
captures of a reference; and it leaves out a variable with no group that no node
reads.

| | Before | After |
| --- | --- | --- |
| components with each body in the fragment (`tests/embed.rs`) | 2027 of 3026 | 2367 of 3026 |
| bodies in the fragment (`tests/embed.rs`) | 4064 of 5299 | 4568 of 5299 |
| borrowing certificate (`--proof-coverage`) | 3901 of 5610 | 4287 of 5610 |
| both certificates, bodies | 3750 | 4121 |
| both certificates, functions | 1750 of 3158 | 1965 of 3158 |

| Reason (bodies out of the borrowing certificate) | Before | After |
| --- | --- | --- |
| a kill that is not a binding or the end of a version | 342 | 76 |
| a place that is not a group path | 215 | 180 |
| a binding that is not in the fragment | 212 | 61 |
| a change of a place with no reference to it | 159 | 8 |
| a borrow that is not in the fragment | 107 | 51 |
| no version fits the binding | 6 | 130 |
| a result with no argument above it | 72 | 76 |
| locals that differ at a join | 33 | 42 |

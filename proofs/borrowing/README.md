> Origin: this proof starts from
> [madmax983/group-borrowing-soundness](https://github.com/madmax983/group-borrowing-soundness)
> at commit `5dd0de3b4af29a28f1afc50c6d4ee15bbe8d0525` (Apache-2.0). Weft extends it. See `../README.md` for the extension list.

# Group Borrowing for Weft: soundness, machine-checked in Verus

A formal model of **group borrowing** (Nick Smith's proposal, written up at
<https://verdagon.dev/blog/group-borrowing>), extended for Weft, with a
[Verus](https://github.com/verus-lang/verus) proof that the checker rules out undefined behaviour.

```
verification results:: 460 verified, 0 errors     (about 80 s)
```

No `assume`, `admit`, `external_body`, extra axioms or `exec_allows_no_decreases_clause`.

## Status

| Milestone | Status | Main theorem | File |
| --- | --- | --- | --- |
| Base (upstream): straight-line programs | proved | `soundness_from_start`, `soundness` | `soundness.rs` |
| B1. Branches and loops (CFG) | proved | `cfg_soundness`, `cfg_soundness_from_start` | `cfg.rs` |
| B2. Captured references (closures, handlers, continuations) | proved | covered by all theorems; `lemma_perform_is_call` | `model.rs`, `closures.rs` |
| B5. Progress | proved | `progress`, `progress_trace`, `cfg_progress` | `progress.rs` |
| B1m. A set of possible groups for each reference (also an infinite wildcard set; rule 4 for the own argument) | proved | `cfg_soundness_m`, `cfg_soundness_w` (wide closure values); `lemma_sel_post`; `lemma_killed_down` | `multi.rs`, `multi_examples.rs` |
| B1+. Locals that start and end (`Alloc`, `Free`) | proved | covered by all theorems except B4; `lemma_preserve_free`, `lemma_preserve_alloc` | `model.rs`, `soundness.rs`, `free_examples.rs`, `reentry_examples.rs` |
| B2+. Closure values that are copied, joined and given to calls (`CopyClo`, `JoinClo`, `CallClo`) | proved | covered by all theorems; `lemma_args_ok_clos`, `lemma_clos_live`, `lemma_cat_clos_from` | `model.rs`, `soundness.rs`, `clo_examples.rs` |
| B3. Inline layout | proved, in a separate refined model | `layout_soundness`, `layout_soundness_from_start` | `layout.rs`, `layout_proof.rs` |
| B3 to B1. Inline steps add no group (the B1 CFG theorem for B3 places) | proved (use after free) | `layout_cfg_no_uaf`, `lemma_erase_step` | `erase.rs`, `erase_examples.rs` |
| B1+. Borrow of a path (`&d.rings[i]`) | proved | covered by all theorems; `BorrowPath` in `lemma_preserve`, `progress` | `model.rs`, `path_examples.rs` |
| Load. A reference that a referent holds (`copy (*r).V.0`, `copy (*r)[i]`) | proved | covered by all theorems; `Load` in `lemma_preserve`, `progress`, `lemma_sel_post`, `lemma_filt_instr` | `model.rs`, `load_examples.rs` |
| B4. Task separation, held groups, straight-line | proved | `task_soundness_held` | `tasks.rs` |
| B4+. Task separation by accesses, on CFGs, with spawn and join | proved | `task_soundness`, `task_soundness_spawn` | `tasks_cfg.rs` |
| Gap 4. Callee bodies (modular soundness): a checked body gives a `callee_effect` | proved | `modular_soundness` | `modular.rs` |
| B1rc. Shared `rc` objects that their handles keep alive (a borrow through an `Rc` handle) | proved | `cfg_soundness_rc`, `thm_cell_moves_rc`; `lemma_removed`, `lemma_cell_fp`, `lemma_plain_node`, `lemma_rc_node`, `lemma_gc` | `rc.rs`, `rc_examples.rs` |

Each milestone has examples that guard against vacuity: an accepted program, a rejected
program, a concrete run of the rejected program that has UB (the rule is necessary), and
a run that meets every hypothesis of the theorem (the hypotheses are satisfiable).

## The rules

* Every reference has a **group**: a local plus a path of child-group labels, e.g.
  `d`, `d.rings*`, `d.rings*.gems*`. A child group holds anything that a mutation can
  destroy: a `Box` target, list elements, a variant payload.
* Any number of references, **mutable or not, may alias** within a group.
* A possibly-mutating use of a reference in group `G` (a `mut` argument of a call)
  **invalidates references into strict child groups of `G`, and nothing else**.
* Writing an inline primitive field invalidates nothing.
* **Joins (B1).** At a CFG join, a reference is valid only if it is valid, with the same
  group, at the end of each incoming edge (the intersection).
* **Captured references (B2).** A closure, an effect handler and a continuation are
  closure values: code plus captured `(reference, is_mut)` pairs. A closure value points
  into each group of its captures, so a call that invalidates one capture invalidates the
  closure value. A call of a closure, a `perform` that a handler handles, and a `resume`
  of a continuation are each a call whose argument list is the explicit arguments plus
  the captured references. A one-shot `resume` consumes the continuation.
* **Places (B3).** A place is a root plus a path of steps. `Field` steps are stable.
  `Variant` (an inline enum payload) and `Kid` (a child group) steps are unstable. A
  `mut(p)` invalidates a reference at place `q` iff `q` is strictly inside `p` through at
  least one unstable step. This is Weft's `strict_prefix(M, Path), crosses_unstable(M, Path)`.
  A mutable argument at an interior place `x.f` has a footprint of the inline part
  `x.f` and the kids owned under `x.f` only.
* **Tasks (B4).** No group in the mutable footprint of one task (the `mut` arguments and
  `Write` targets of its calls, invokes and writes) overlaps a group that the other task
  holds (a reference or a captured reference, at any point). Two groups overlap if they
  have the same root and one path is a prefix of the other.

* **Tasks by accesses (B4+).** No group that one task writes (a `mut` argument of a call
  or an invoke, a `Write` target) overlaps a group that the other task accesses (a source of
  `Child`, `Read`, `Write` or `Load`, an argument of a call, a capture of `MkClosure`, an argument or
  a capture of `Invoke`): `separated_acc`. A task can hold a reference into a group that the
  other task writes, but it must not use it. With spawn and join: the parent checks this
  rule at the nodes where the child is active (`w0405`), and the spawn is a mutation of the
  child writes for the parent checker (`spawn_kill`).

## The theorems

### Base and B2 (`soundness.rs`)

```rust
pub proof fn soundness_from_start(prog: Seq<Instr>, trace: Seq<DState>)
    requires
        is_trace(prog, trace),                       // any execution: any indices, any callees
        wf(trace[0]),                                // any well-formed starting heap
        check(initial_sstate(trace[0]), prog),       // the checker accepts prog
    ensures
        forall|k: int| 0 <= k < trace.len() && k < prog.len() ==> !#[trigger] ub(trace[k], prog[k]),
```

The statement is the upstream statement. `Instr` now also has `MkClosure` and `Invoke`
(B2), so the theorem covers programs that make and call closures, handlers and
continuations. `soundness` is the same with any start state `ss0` such that
`inv(trace[0], ss0)`. The two steps of the proof are public:
`lemma_preserve` (`inv(s, ss) && instr_ok(ss, i) && step(s, i, s2) ==> inv(s2, post(ss, i))`)
and `lemma_no_ub` (`inv(s, ss) && instr_ok(ss, i) ==> !ub(s, i)`).

`ub` is a dereference of a reference whose allocation is gone, or whose address now holds
a *different* allocation or type (allocation stamps act as provenance). For `Invoke`, a
captured pointer that is not live is UB too.

### B1 (`cfg.rs`)

```rust
pub proof fn cfg_soundness(cfg: Cfg, ss0: SState, ann: Seq<SState>, path: Seq<nat>, trace: Seq<DState>)
    requires
        inv(trace[0], ss0),
        cfg_check(cfg, ss0, ann),        // the fixpoint state of each node is accepted
        is_cfg_trace(cfg, path, trace),  // the run follows CFG edges; node path[k] runs in trace[k]
    ensures
        forall|k: int| 0 <= k < trace.len() ==> !#[trigger] ub(trace[k], cfg[path[k] as int].instr),
```

`cfg_soundness_from_start` is the same with `wf(trace[0])` and `ss0 = initial_sstate(trace[0])`.
`cfg_check` requires `instr_ok(ann[n], cfg[n].instr)` at each node,
`sub_state(ann[0], ss0)`, and `sub_state(ann[m], post(ann[n], cfg[n].instr))` for each edge
`n -> m`. `sub_state(a, b)` means: same locals, and the references and closure values of
`a` are a sub-map of those of `b`.

* **Key lemma** `lemma_inv_sub`: `inv(s, ss) && sub_state(ss2, ss) ==> inv(s, ss2)`.
* `lemma_join_sub` and `lemma_join_greatest`: `join` (the intersection) is the greatest
  state that is `sub_state` of both inputs. So the fixpoint of the intersection join meets
  `cfg_check`, and so does any smaller annotation.
* `lemma_linear_cfg_check`: `check(ss0, prog)` gives `cfg_check` on the straight-line CFG.

### B1m (a set of possible groups; `multi.rs`)

```rust
pub proof fn cfg_soundness_m(cfg: Cfg, ss0: SState, ms0: MState, ann: Seq<MState>, path: Seq<nat>, trace: Seq<DState>)
    requires
        inv(trace[0], ss0),
        sel(ss0, ms0),                    // ss0 gives each reference of ms0 one of its groups
        cfg_check_m(cfg, ms0, ann),
        is_cfg_trace(cfg, path, trace),
    ensures
        forall|k: int| 0 <= k < trace.len() ==> !#[trigger] ub(trace[k], cfg[path[k] as int].instr),
```

The checker state `MState` gives each valid reference (and each captured reference of
a closure value) a set of possible groups. A run gives it one of them: the group of the
binding that the run did. A call kills a reference if a mutable argument, with one of
its possible groups, kills one of the possible groups of the reference (`killed_m`); a
free of `x` kills it if one of its possible groups has the root `x`. `cfg_check_m` has
the edge rule `sub_m(ann[m], post_m(ann[n], instr))`: the successor keeps some of the
references, each with the same groups or more. So at a join a reference can keep the
union of the groups of the two sides (the Weft rule for `points_into` with more than
one place).

The proof reduces to B1. A B1 state `ss` selects an `MState` `ms` (`sel`) if it gives
each reference of `ms` one group of its set. `lemma_sel_post` (static): if `ss` selects
`ms` and `instr_ok_m(ms, i)`, then `instr_ok(ss, i)` and `post(ss, i)` selects
`post_m(ms, i)`. `lemma_cfg_inv_along_m` builds the selected B1 state along a run, and
`lemma_preserve` and `lemma_no_ub` give the result. `lift` maps a B1 state to B1m
(each group as a set of one group). `multi_examples.rs`: B1m accepts `join_cfg`
(`r = &a` or `r = &b`, then a read of `r`), which B1 rejects with each annotation;
B1m rejects `join_free_cfg` (a free of `b` before the read); a run of it has UB; a run
of `join_cfg` meets each hypothesis of `cfg_soundness_m`.

Wildcard sets and rule 4. The sets of B1m are `ISet<Group>` (a vstd `Set` is
finite), so a reference can have the wildcard set `down_set(g)`: each group at or
below `g` (a wildcard place of the facts, a side of a split). Rule 3 on such a set is
a kill by overlap (`lemma_killed_down`): a mutable argument kills it exactly when one
of the two groups is at or below the other, as the wildcard rules of W0301. A call
does not kill a reference through an explicit argument that is the reference itself
(`killed_mo`, `is_own`, `arg_vars`): in a run that argument has the group of the
reference, and no group is a strict child group of itself (rule 4 of W0301). In the
same way the anchor rule `ret_ok_m` does not count the argument of the result
(`ret_own`). `lemma_sel_post_call` proves both against B1. `multi_examples.rs`:
`example_overlap_kills` (a mutable argument below the base of a wildcard reference
kills it, but not a reference to the base only), `example_own_keeps` and
`example_own_anchor` (the own rules keep a reference and an anchor that the rules
without them kill).

B1m has all the instructions of B1, B1+ and B2+. `BorrowPath { dst, x, path }` gives
`dst` the one group `x` plus `path`. `CopyClo` copies the captured sets of a closure
value, `JoinClo` gives the captured sets of each part, one list after the other, and `CallClo` kills with the captured sets of its closure arguments too
(`hcall_sets`, `lemma_sel_cat_clos`). A call with a result (the `in` form of ADR 0005)
anchors the result in each group of the argument set: `anchor_set` cuts each group to
the length `up`, and `ret_ok_m` needs each group of the set to be at least `up` long and
the call not to kill the anchor set.

Wide closure values (`cfg_soundness_w`; track P). A closure list that holds
itself (`fs = Next(|| ..., fs)` in a loop) has no fixed list of captured
references: each round adds the captures of one more closure value. The check can
give such a closure value a static list that covers the list of each run. The
closure values of the set `w` are wide. `clo_sub(a, b, wide)` is `sub_seq_m` if
the value is not wide. Else it is a cover (`cov_n`): each item of the run list is in
an item of the static list (`in_item`: its set is a subset, and the static item is
mutable if the run item is mutable). `sub_w` and `cfg_check_w` are `sub_m` and
`cfg_check_m` with `clo_sub`. `sel_w(ss, ms, w)` is a state `m2` with exact lists that
`ss` selects (`sel`) and that is below `ms` (`sub_w`). So a cover only gives the check
more groups, and a kill through a captured reference of a run is also a kill of the
check (`lemma_caps_killed_cov`). `wide_ok` keeps the result index of a call exact: a
`CopyClo` or a `JoinClo` into a closure value that is not wide has no wide source, and
an `Invoke` or a `CallClo` whose result has a captured reference as its argument runs
no wide closure value. `lemma_post_w` moves `sub_w` through `post_m`, and
`lemma_sel_post_w` moves `sel_w` through a step. `cfg_soundness_w` has the
hypotheses of `cfg_soundness_m`, with `cfg_check_w` in place of `cfg_check_m`. With an
empty `w`, `cfg_check_w` is `cfg_check_m` (`lemma_cfg_check_m_w`).

### B1+ (`Alloc` and `Free`; track P stage P5)

`Instr` has two more instructions:

* `Alloc { x }`: local `x` gets a new allocation at a free address, with the next stamp
  and no kids (a `Live` of a local, a local of a loop body that starts again). The
  checker needs `x` not in `ss.locals`, and adds it. With no free address, `Alloc`
  aborts safely (out of memory, `aborts`).
* `Free { x }`: local `x` ends (a `Dead`, a move of the owner). The step is the effect
  of a callee that gets the root of `x` as a mutable argument (it can free anything
  below the root), then the root allocation and `x` go away (`drop_local`). The real
  free is one of these runs. The checker needs `x` in `ss.locals`; `post_free`
  removes `x` and kills each reference and each closure value with a group of root
  `x`, the root group too.

`lemma_preserve_free` reuses the frame lemma of a call (`lemma_preserve_call_ptrs`),
then `lemma_ptr_ok_drop`: a route from another root never passes the root of `x`, as no
allocation owns it. `lemma_preserve_alloc`: routes from the old allocations do not
reach the new address. All theorems keep their statements. B4 (`task_soundness`) needs
`no_frees(p0)` and `no_frees(p1)`: the two tasks share the locals.
`free_examples.rs` has the vacuity guards: an accepted program that frees a local and
borrows it again after an `Alloc`, a rejected use after a free, a run of the rejected
program with UB, and a run of the accepted one that meets each hypothesis of
`soundness`.

`reentry_examples.rs` has the vacuity guards for a local that starts again on a back
edge (the re-entry edge of a `multi` resume, `docs/ir.md` 6.5). B1 needs the same
locals on the two sides of a join (`sub_state`). So, after a `Free` of `d`, the
back edge to a node where `d` exists must have an `Alloc` of `d`, then a call that
gets a new mutable borrow of `d` (the call fills the new allocation), then the new
binding of each reference of root `d`. The checker accepts `reentry_ok` (this
order) and rejects `reentry_no_start` (no `Alloc` on the back edge: the locals
differ at the join) and `reentry_stale` (no new binding of `rd` after the `Alloc`).
A run of `reentry_stale` reads through the dangling `rd` (UB), and a run of
`reentry_ok` that takes the back edge meets each hypothesis of `cfg_soundness`. The
model does not change.

### B2+ (closure values as call arguments; track P stage P8)

`Instr` has three more instructions:

* `CopyClo { cdst, csrc }`: `cdst` gets a copy of the captured pointers of
  `csrc`. The checker copies the captured groups, or removes `cdst` if
  `csrc` is not valid (as `Copy` does for a reference).
* `JoinClo { cdst, cs }`: `cdst` holds the closure values `cs` (a vector or
  a tuple of closures). It gets the captured pointers of each closure value
  of `cs`, one list after the other (`join_clos`, with `cat_clos`). A run of
  `cdst` can run any of them, so it passes all of these pointers. The checker
  does the same with the captured groups, or removes `cdst` if a value of `cs`
  is not valid.
* `CallClo { args, clos, ret }`: a call that also gets the closure values
  `clos`. The callee can invoke them, so the call passes the explicit
  argument pointers, then the captured pointers of each closure value in
  order (`hcall_ptrs`, with `cat_clos`), each with its mode, to the same
  `callee_effect`. The checker uses the same list of groups
  (`hcall_groups`): a mutable capture of a closure argument kills the
  references and closure values below it, as a mutable argument does. The
  closure values stay in the caller. A closure value with a dead capture
  is UB (`clos_live`).

`lemma_args_ok_clos` (by induction on `clos`) gives the captured pointers in
the groups of the checker, so preservation is `lemma_preserve_call_ptrs`
again. `lemma_clos_live` gives no UB and the steps of progress. B4
(`tasks.rs`) treats `CallClo` as a call with this argument list. The vacuity
guards are in `clo_examples.rs`: a program copies a closure value that
changes `d` and gives the copy to a call. The checker accepts a read of `rd`
after the call and rejects a read of `ring`; a run of the rejected program
has UB (the callee invokes the copy, and the copy frees the ring), and a run
of the accepted one meets each hypothesis of `soundness_from_start`.

### B1+ (`BorrowPath`; track P stage P4, fields)

`Instr::BorrowPath { dst, x, path }` is `dst = &x.p` for a place `p` below local `x`
through the child groups `path`, with runtime-chosen indices (`&v[i]`, `&w.items[i]`).
The step follows a route from the root of `x` whose labels are `path`; with no such
route it aborts safely (`aborts`, an index out of range). The checker needs `x` in
`ss.locals` and gives `dst` the group `x.path`. `Borrow` is the case with no path.
`lemma_preserve` has the case (the route is the witness of `reaches`). The other
theorems keep their statements. `path_examples.rs` has the vacuity guards: an
accepted program (`ring = &d.rings[i]; ring.hp; d.damage(10); d.hp`), a rejected one
(the read of `ring` after `d.damage(10)`), and a run of the accepted one that meets
each hypothesis of `soundness`.

### B1rc (shared `rc` objects; `rc.rs`; track P)

```rust
pub proof fn cfg_soundness_rc(k: nat, rr: Set<Local>, hg: Map<Local, Local>, cfg: Cfg, rb: Seq<Option<Local>>,
    ss0: SState, ms0: MState, ann: Seq<MState>, w: Set<CVar>, path: Seq<nat>, trace: Seq<RState>)
    requires
        params_ok(k, rr, hg),               // group roots rr and handles hg are locals below k
        rc_cfg_ok(k, rr, hg, cfg, rb, ann),  // the conditions of B1rc on the CFG
        cfg_check_w(cfg, ms0, ann, w),       // B1m accepts the CFG, unchanged, with wide closure values w
        rc_inv(k, rr, hg, trace[0], ss0, ms0),
        is_rc_trace(k, rr, hg, cfg, rb, path, trace),
    ensures
        forall|j: int| 0 <= j < trace.len() ==> !#[trigger] ub(trace[j].v, cfg[path[j] as int].instr),
```

An `Rc` handle points to a shared object. The object goes away with its last handle,
so ownership is not a forest: B1 cannot state it. B1rc adds the shared objects to
the run, and keeps the checker. The run state `RState` is a B1 state `v`, the
objects `og` (each with the group root of its type, a local of `rr`), and the handles
`held` (the object that each handle local holds now). An object is a root of the
forest of `v`: the ghost local `k + a` holds the object at address `a`, above each
real local. Between two nodes a run can make an allocation with no owner and no
local into an object (`adopt`: the result of `Rc.new`), give a handle with no object
an object of its group (`init`: `Rc.new`, a clone, a handle that a call gives
back), and free an object that no handle holds (`gc`: the B1 free of its ghost
local, so a callee effect can free each allocation below it). A node with an
instruction of B1 is a B1 step (`plain_step`); it can take the object away from a
handle `h` only if it is a call with a mutable argument at the root of `h` (a new
value of the handle) or the free of `h` (`fp_handle`). A borrow through `h` (a
node of `rb`) is a `BorrowPath` of the group root of `h` for the checker, and a
`BorrowPath` from the object that `h` holds now for the run (`rc_step`). The run
must hold an object in `h` at the borrow (a handle local in scope always does).

The checker is B1m on the same CFG. After a borrow through `h`, the set of the
reference has the group of the object root with the path, and a group of `h` below
its root (the handle place `h.*` of the checker, `rc_node_ok`). `tr` reads each set
of the checker in a run state: a group of a real local stays, and a group of `h`
below its root, with the object root `r.path` in the same set, gives the group
`(k + held[h]).path` (`wit`). So a reference with the groups `{T.items*, a.*, b.*}`
can point into the object of `a` or into the object of `b`. The proof reduces to
B1 as B1m does: a B1 state of the run selects `tr` of the checker state
(`sel_tr`). A kill of `r.p` by B1m covers the kill in each object of group `r`
(`lemma_killed_cov`, `lemma_tr_post`). A step that takes the object away from `h`
kills each reference and each closure value with a group of `h` below its root
(`lemma_removed`: the mutable argument at the root of `h` has the root group of
`h`, by `lemma_root_group`); a call with a result must not take an object away
(`no_cell_mut`), because the result can depend on the handle. `gc` frees an object
that no valid reference points into, since each witness names a handle that holds
its object (`lemma_gc`). `lemma_rc_along` builds the selected B1 state along a
run; `lemma_no_ub` gives the result. The checker, `multi.rs` and all other
theorems are unchanged.

`rc_examples.rs` has the vacuity guards: the checker accepts `r = &a.*; b ends;
read r` for two handles of one object (the end of `b` does not kill `r`) and
rejects `r = &a.*; a ends; read r` with each annotation; a run of the rejected
program has UB (the object goes away with `a` by `gc`, then the read hits it); a
run of the accepted program, with `adopt` and two `init` steps, meets each
hypothesis of `cfg_soundness_rc`.

Moves of a handle. B1rc has no move of a handle: a handle keeps its object until a
`Free` of it or a mutable call argument at its root group (`fp_handle`). After a move
the new owner can free the object. If the handle still held it in the run, the run of
B1rc would not be the run of the program. So a move must be at a call that can take
the object away. `lemma_cell_fp`: if the set of a mutable argument of a `Call` has
only the root group of handle `h`, then in each state of the invariant (`rc_inv`)
the argument points to the root of `h`, and `fp_handle` holds. `thm_cell_moves_rc`
gives this on each step of a run at such a node. So the run can drop the object of
`h` there, as the program does. The glue gives the node that moves a handle that the
body borrows through a new mutable reference to the handle itself. The verified check
`ir_rc::rc_moves_ok` (on the mirror and the rows of the facts) puts a body with each
other move of such a handle outside the proofs, and the link theorem
`thm_ir_rc_no_ub_checked` has it as a hypothesis.

Limits. A new value of a handle is a call that changes its root group in the mirror. B1rc does
not ask where the handle is in the program, so the glue (`factgen/embed.rs`, `Retry::handles`)
names three more kinds of handles, each a local with a group below its root: a root whose one
handle place is in a field (`(*s).h.*`: the root of the referent of `s` is the handle), a handle
local with no handle place in the facts (a group `h.*` with a label of its own), and the outer
handle of `Rc<Rc<T>>` when no node changes the outer objects (it holds the inner object too). A
handle at a group root (in each object of an `rc` type) is not a handle of B1rc: a borrow through
it is outside the mirror.

### Load (a reference that a referent holds; track P)

`Instr::Load { dst, src, held }` is `dst = copy (*src).p`: a copy of a reference
that the referent of `src` holds, at an inline place `p` of the referent or in an
allocation that the referent owns (`copy (*r).V.0`, `copy (*r)[i]`). The heap of the
model holds no references (see "Scope and limitations"). So the reference variable
`held` stands for the reference in that slot: the variable of the value of the
referent, or of the slot (the facts give each heap slot variables of its own,
`docs/ir.md` 6.6). The load reads through `src`, so a dangling `src` is UB
(`ub`). The step needs a live `src` and copies `held` into `dst` (as `Copy`: if
`held` has no pointer, `dst` has none). The checker needs `src` in `ss.vars`
(`instr_ok`) and gives `dst` the group of `held`, or removes `dst` if `held` is not
valid (`post`). B1m does the same with the sets of groups (`instr_ok_m`, `post_m`).
B4+ counts a load as an access of the group of `src` (`acc_group`). Each theorem
keeps its statement: `lemma_preserve`, `progress`, `lemma_sel_post`,
`lemma_step_orgs`, `lemma_filt_instr`, `lemma_filt_step` and `lemma_clean_step`
have the case.

`load_examples.rs` has the vacuity guards: an accepted program (`load_ok`: after
`d.damage(10)`, a load through `rd` of the held `rd`, then a read through the loaded
reference), a rejected load through the killed `ring` (`load_bad_src`) and a
rejected read through a load of the killed `ring` (`load_bad_held`), a run of each
rejected program with UB, and a run of the accepted one that meets each hypothesis
of `soundness_from_start`.

### B3 to B1 (`erase.rs`)

```rust
pub proof fn layout_cfg_no_uaf(sc: Schema, c: LCfg, ss0: SState, ann: Seq<SState>,
                               path: Seq<nat>, trace: Seq<LState>)
    requires
        lwf(sc, trace[0]),                      // a forest with the layout of the types
        inv(erase_state(trace[0]), ss0),
        cfg_check(erase_cfg(c), ss0, ann),      // the B1 checker accepts the erased CFG
        inline_srcs_ok(c, ann),                 // the source of each Field and Variant is valid
        is_lcfg_trace(sc, c, path, trace),      // any run of the B3 CFG
    ensures
        forall|k: int| 0 <= k < trace.len() ==> !#[trigger] luaf(trace[k], c[path[k] as int].instr),
```

The B1 view of a B3 program erases the inline path of each pointer: an interior
pointer is a pointer to its allocation (`erase_ptr`), and the group of a place is its
root and its hop labels. `erase_instr` maps `Field` and `Variant` to `Copy`, `Read` to a
`Call` with an immutable argument, `Write` to a `Call` with a mutable argument (B1 data
has no types), and keeps the other instructions. `lemma_erase_step`: each B3 step is a
B1 step of the erased instruction (the B3 footprint of a callee is inside the B1
footprint, `lemma_erase_fp`). So the B1 CFG theorem gives: no B3 run goes through a
pointer whose allocation is gone (`luaf`). This is the reason why the embedding check
(`proofs/link`) can give a reference the group of the steps into child groups of its
place, and treat each field step as a copy. The B1 view does not cover type confusion:
`erase_examples.rs` has a run of `en_bad` that the B1 checker of the erased CFG accepts,
with no use after free, and with a read through a variant that is not active (`lub`).
The B3 rule (`Variant` is unstable) rejects that program (`example_en_rejected`), and
the Weft facts follow the B3 rule.

### B2 (`closures.rs`)

```rust
pub proof fn lemma_perform_is_call(s, ss, h: CVar, args, ret, cvars: Seq<Var>, s2)
    requires
        s.clos.contains_key(h), ss.clos.contains_key(h),
        caps_in_vars(s, ss, h, cvars),   // variables cvars hold the captures of h, with their groups
    ensures
        step(s, perform(h, args, ret), s2) <==> step(s, Instr::Call { args: args + cap_args(ss, h, cvars), ret }, s2),
        ub(s, perform(h, args, ret)) <==> ub(s, Instr::Call { args: args + cap_args(ss, h, cvars), ret }),
        instr_ok(ss, perform(h, args, ret)) <==> instr_ok(ss, Instr::Call { args: args + cap_args(ss, h, cvars), ret }),
        post(ss, perform(h, args, ret)) == post(ss, Instr::Call { args: args + cap_args(ss, h, cvars), ret }),
```

This is Weft's central claim: a perform is checked, and runs, like a call with the
handler's footprint.

### B5 (`progress.rs`)

```rust
pub proof fn progress(s: DState, ss: SState, i: Instr)
    requires
        inv(s, ss),
        instr_ok(ss, i),
    ensures
        !ub(s, i),
        (exists|s2: DState| #[trigger] step(s, i, s2)) || aborts(s, i),
```

`aborts(s, i)` lists the defined, safe aborts. Each one is a failed runtime check on live data:

* `Child`: the index is out of range (the child group has no element now);
* `Read`, `Write`: the field index is out of range of the inline data. The base model has
  no static types, so the checker cannot exclude this case. B3 adds types: there an
  out-of-bounds access is UB, and the checker excludes it;
* `Call`, `Invoke` with a returned reference: no allocation exists at the requested path
  (for example `get(list, i)` with `i` out of range), so the callee aborts.

`progress_trace` (straight-line) and `cfg_progress` (CFG) lift this to runs: each accepted
run can go on, along each successor edge, until it ends or aborts safely.

### B3 (`layout.rs`, `layout_proof.rs`)

```rust
pub proof fn layout_soundness_from_start(sc: Schema, prog: Seq<LInstr>, trace: Seq<LState>)
    requires
        wf_schema(sc),                           // a consistent type schema
        lwf(sc, trace[0]),                       // ownership forest; each object has the layout of its type
        lcheck(sc, linitial(trace[0]), prog),    // the checker (Weft places) accepts prog
        is_ltrace(sc, prog, trace),
    ensures
        forall|k: int| 0 <= k < trace.len() && k < prog.len() ==> !#[trigger] lub(sc, trace[k], prog[k]),
```

`layout_soundness` is the same with any start state that satisfies `linv`. `lub` is a
use after free, a **type confusion** (a pointer path through a variant that is not active
now), or an access **outside the layout** of the type (a field index out of range, or a
non-primitive target). The key lemmas are `lemma_reads_in_region` (inline frame) and
`lemma_not_full_fp` (field-sensitive kids).

### B4 (`tasks.rs`)

```rust
pub proof fn task_soundness(p0: Seq<Instr>, p1: Seq<Instr>, ss0: SState, ss1: SState,
                            sched: Seq<nat>, trace: Seq<TState>)
    requires
        inv(tview(trace[0], 0), ss0),
        inv(tview(trace[0], 1), ss1),
        check(ss0, p0),
        check(ss1, p1),
        separated(ss0, p0, ss1, p1),
        separated(ss1, p1, ss0, p0),
        is_itrace(p0, p1, sched, trace),   // any interleaving; sched[k] picks the task of step k
    ensures
        forall|k: int, t: nat|
            0 <= k < trace.len() && t < 2 && #[trigger] task(trace[k], t).pc < prog_of(p0, p1, t).len() ==> {
                let i = prog_of(p0, p1, t)[task(trace[k], t).pc as int];
                &&& !ub(tview(trace[k], t), i)
                &&& race_free(tview(trace[k], t), i, tview(trace[k], other(t)), tss(ss0, ss1, p0, p1, trace[k], other(t)))
            },
```

`race_free` means: no allocation that the step of `i` can change or free (`writes`) is
reachable (`reach`: equal to, or below, the target) from a valid reference or a valid
captured reference of the other task. This holds at each point of each interleaving, so
it holds between any two accesses. The proof reuses the frame lemma
`lemma_ptr_survives` and adds `lemma_shared_overlap` (two valid pointers that reach the
same allocation have overlapping groups).

### B4+ (`tasks_cfg.rs`)

```rust
pub proof fn task_soundness(c0: Cfg, c1: Cfg, ss0: SState, ss1: SState, a0: Seq<SState>, a1: Seq<SState>,
                            sched: Seq<nat>, trace: Seq<TState>)
    requires
        inv(tview(trace[0], 0), ss0),
        inv(tview(trace[0], 1), ss1),
        cfg_check(c0, ss0, a0),            // B1 accepts each task on its own CFG
        cfg_check(c1, ss1, a1),
        separated_acc(c0, a0, c1, a1),     // writes of task 0 against accesses of task 1
        separated_acc(c1, a1, c0, a0),
        cfg_no_frees(c0),                  // no `Alloc` and no `Free`: the tasks share the locals
        cfg_no_frees(c1),
        is_ctrace(c0, c1, sched, trace),   // any interleaving; each task follows its CFG edges
    ensures
        forall|k: int, t: nat|
            0 <= k < trace.len() && t < 2 && #[trigger] task(trace[k], t).pc < cfg_of(c0, c1, t).len() ==> {
                let i = cfg_of(c0, c1, t)[task(trace[k], t).pc as int].instr;
                let o = other(t);
                &&& !ub(tview(trace[k], t), i)
                &&& task(trace[k], o).pc < cfg_of(c0, c1, o).len() ==> acc_race_free(
                    tview(trace[k], t), i, tview(trace[k], o), cfg_of(c0, c1, o)[task(trace[k], o).pc as int].instr)
            },
```

`acc_race_free(s, i, so, j)`: no allocation that the step of `i` can change or free is
reachable from a pointer that the pending step `j` of the other task reads, writes or passes
(`touches`). A task at `pc == cfg.len()` is finished: an exit node goes there.
The accesses of a `CallClo` (B2+) are its arguments and the captures of its closure
values (`hcall_groups`), as for an invoke. A `CopyClo` or a `JoinClo` accesses nothing.

```rust
pub proof fn task_soundness_spawn(cp: Cfg, ssp: SState, annp: Seq<SState>, sp: Seq<bool>, jn: Seq<bool>,
                                  act: spec_fn(int) -> bool, cc: Cfg, annc: Seq<SState>,
                                  sched: Seq<nat>, trace: Seq<TState>)
    requires
        inv(tview(trace[0], 0), ssp),
        cfg_check(cp, ssp, annp),                  // the parent
        cfg_check(cc, annc[0], annc),              // the child
        sp.len() == cp.len(), jn.len() == cp.len(),
        spawn_start(cp, annp, sp, annc),           // the child starts with a part of the parent state
        spawn_kill(cp, annp, sp, wr(cc, annc)),    // the spawn is a mutation of the child writes
        act_closed(cp, sp, jn, act),               // `act` is closed under the rules of `active`
        w0405(cp, annp, act, cc, annc),            // the access rule at the nodes of `act`
        cfg_no_frees(cc),                          // no `Alloc` or `Free` in the child,
        pno_frees(cp, sp, act),                    // nor at a spawn node or a node of `act`
        is_strace(cp, cc, sp, jn, sched, trace),   // a spawn node starts the child; a join node waits
    ensures
        // no UB of the pending parent step, no UB of the pending child step, and the two do not race
```

The child starts after the instruction of a spawn node, with copies of the references and the
closure values of the parent. The parent can run an instruction of a join node only when the
child is finished. The key lemmas: `lemma_filt_step` (the invariant of a task without the
references in strict child groups of the other task's writes is preserved), `lemma_clean_step`
(the parent annotation in the window of the child stays clean), `lemma_other_keeps` (the frame
lemma for a step that kills no group that the other task holds) and `lemma_acc_race_free`.

### Gap 4 (`modular.rs`; track P)

```rust
pub proof fn modular_soundness(cfg: Cfg, ss0: SState, ann: Seq<SState>, org: Seq<Org>,
                               ps: Seq<(Ptr, bool)>, path: Seq<nat>, trace: Seq<DState>)
    requires
        inv(trace[0], ss0),
        no_garbage(trace[0]),            // each allocation with no owner is the root of a local
        params_live(trace[0], ps),       // the argument pointers of the call are live
        cfg_check(cfg, ss0, ann),        // the checker accepts the body
        body_ok(cfg, ann, org, ps),      // each mutable target is a parameter flagged is_mut or an own local
        org_ok(trace[0], ps, org[0]),    // the origins are true at the entry
        is_cfg_trace(cfg, path, trace),  // any run of the body in the state of the caller
    ensures
        forall|k: int| 0 <= k < trace.len() ==> #[trigger] callee_effect(trace[0], ps, trace[k].heap, trace[k].next_stamp),
```

Each B-theorem models a call as `callee_effect`. This theorem shows that a
checked body gives such an effect, with all instructions of B1+ and B2+.
The body runs in the state of the caller, with the argument pointers `ps`.
The origins (`Org`) are a second static annotation: for each reference
variable and each captured reference of a closure value of the body, the
parameter that it comes from (`Src::Param`) or an own local of the body
(`Src::Own`), and the set `own` of the own locals at the node. An `Alloc`
adds an own local and a `Free` removes it. A `Borrow` or a `BorrowPath` of an
own local gives `Src::Own`; of a local of the caller (a global of the callee)
it gives no origin. `body_ok` is `org_flow` (the origins follow each edge and
name only references that `ann` holds), no own local at the entry, and
`mut_ok` at each node: the source of a `Write`, each mutable argument of a
`Call`, each mutable argument and capture of an `Invoke` or a `CallClo` has
an origin that `ps` flags `is_mut` or an own local, and a `Free` frees an own
local.

* Origins, not groups: two parameters can have one group (`&d.rings[0]` and
  `&d.rings[1]`). A change below the immutable one is in the group of the
  mutable one, but not in its footprint.
* Own locals: the root of an own local is a new allocation (its stamp is not
  older than the call, `own_ok`). A good anchor (`good_anchor`) is a mutable
  parameter or a new allocation. Below a good anchor there is no allocation
  of the start heap outside the footprint.
* A returned reference gets the origin of its argument only in the plain form
  (`up` 0). The `in` form starts above the argument and gets no origin.
* `no_garbage` is necessary: `wf` allows an allocation with no owner that is
  not a local, and `callee_effect` lets a callee take ownership of it. A
  second call can then change it.
* Key lemma `lemma_not_below_now`: an allocation of the start heap that is
  not below a mutable argument is not strictly below a good anchor later in
  the run. Its owner is outside the footprint, so the owner did not change,
  and ownership is unique.
* The frame (`lemma_step_frame`), the own locals (`lemma_step_own`) and the
  origins (`lemma_step_orgs`) hold across each step, so the frame holds at
  each point (`lemma_modular_along`).

## The model

* **Heap (`model.rs`):** allocations with a stamp, a type, inline `data`, and labelled
  owning `kids`. Ownership is a forest rooted at the locals (`wf`).
* **Instructions:** `Borrow` (`&x`), `Child` (`&src.label[i]` with a runtime-chosen
  `i`), `Copy`, `Read`, `Write` (an inline field), `Call`, `MkClosure`, `Invoke`.
* **Calls are arbitrary.** A call passes a list of `(pointer, is_mut)` arguments, which
  may alias. Its effect is *any* new heap that keeps the ownership forest well-formed and
  changes nothing outside what the mutable arguments own (`callee_effect`). A call can
  return a reference into a child group of one of its arguments.
* **The `in` form (ADR 0005).** A returned reference (`Ret { arg, up, path, .. }`) is
  anchored: the call resolves it in the new heap from an ancestor `anc` of the argument,
  `up` steps above it (`anchored`). The checker needs the anchor group
  (`anchor_group(g, up)`, the group of the argument less its last `up` labels) to stay
  alive (`ret_ok`), not the group of the argument. So a call can mutate a group above
  the argument and still return a reference below the anchor. With `up == 0` this is the
  old rule. `lemma_anchor_survives` gives the route from the root to `anc` in the new
  heap, and `lemma_resolve_same_end` shows that the result stays in its static group.
  `ret_examples.rs` has the vacuity guards: `pick` with `mut(w.entities)` and a result
  in `w.entities[]` is accepted with `up == 1` and rejected with `up == 0`, and a run of
  the accepted program meets each hypothesis of `soundness_from_start`.
* **Closure values** hold copies of the captured pointers. `Invoke` passes the explicit
  argument pointers plus the captured pointers to the same `callee_effect`.
* **CFG (`cfg.rs`):** nodes with one instruction and successor edges. The model does not
  evaluate branch conditions: a run can take any edge.
* **Layout (`layout.rs`):** a type schema gives each type a size and a shape (primitive,
  struct with fields at fixed offsets, or enum with a tag slot and a payload). `data.len()`
  is the size of the type. A pointer is an allocation plus an inline path. Child-group
  labels are owned by inline paths of the type. The checker tracks places in structured
  form (hops through child groups, then an inline tail) and applies the Weft rule to the
  flat path. The checker tracks static types, so it rejects out-of-bounds accesses.
* **Tasks on CFGs (`tasks_cfg.rs`):** each task runs on its own CFG (B1). A parent and a
  child share the heap and the locals. The child starts at a spawn node of the parent and the
  parent waits for it at a join node.
* **Tasks (`tasks.rs`):** two tasks share the heap and the locals. Each task has its own
  variables, closure values and program counter.

## The proof idea

The invariant (`inv`) says that every reference and every captured pointer that the
checker considers valid is live, and can be reached from its group's root local by a
route whose labels are exactly the group's path.

1. **Unique routes.** Ownership is a forest, so each allocation has exactly one route from
   the roots (`lemma_resolve_unique`). Anything a callee could free is a strict
   descendant of some mutable argument, so it lies in a strict child group of that
   argument's group. Those are exactly the references the checker kills (`lemma_ptr_not_below`).
2. **Frame.** Every other pointer's route avoids the callee's footprint, so both the route
   and the allocation survive the call (`lemma_route_preserved`, `lemma_ptr_survives`).
3. **Joins (B1).** The invariant holds for each subset of the valid references.
4. **Inline frame (B3).** A valid inline path reads a tag slot inside the region of another
   valid path `fp` only if it extends `fp` through a `Variant` step
   (`lemma_reads_in_region`). With unique routes, a kid that a mutable argument at `x.f`
   can free has a place `x.f ... Kid ...` (`lemma_not_full_fp`). The Weft rule kills both.
5. **Tasks (B4).** By unique routes, a write of one task and a reach of the other at the
   same allocation give overlapping groups, which the separation rule forbids.

## Sanity checks

| File | Accepted | Rejected | UB run of the rejected program | Hypotheses satisfiable |
| --- | --- | --- | --- | --- |
| `examples.rs` (base) | `damage_prefix`, `attack` (mutable aliasing, Rust rejects it), `power_up` (sibling child group) | `damage_bad` | `example_damage_bad_is_ub` | `example_soundness_applies` |
| `cfg_examples.rs` (B1) | `loop_ok` (rebinds `ring` in the loop) | `loop_bad` (binds `ring` before the loop), for every annotation | `example_loop_bad_is_ub` (second iteration) | `example_cfg_soundness_applies` (takes the back edge) |
| `clo_examples.rs` (B2+) | `hcall_ok` (a copy of a closure value is given to a call; `rd` stays valid) | `hcall_bad` (the call kills `ring` through the mutable capture of the copy) | `example_hcall_bad_is_ub` | `example_hcall_soundness_applies` |
| `closures.rs` (B2) | `handler_ok`, `closure_ok` (a closure that changes `d.rings*` keeps `d.armor*`) | `handler_bad` (perform kills `ring`), `closure_bad` (closure killed with its capture), `resume_twice` | `example_handler_bad_is_ub`, `example_closure_bad_is_ub` | `example_handler_soundness_applies` |
| `multi_examples.rs` (B1m) | `join_cfg` (a join of `&a` and `&b`; B1 rejects it with each annotation) | `join_free_cfg` (a free of `b` after the join), for every annotation | `example_join_free_has_ub` | `example_join_sound` |
| `progress.rs` (B5) | `example_progress_step` (a step exists) | `example_no_progress_without_check` (no step, no abort, UB) | — | `example_progress_abort` (accepted, aborts safely) |
| `layout_examples.rs` (B3) | `fs_ok` (`&w.items[i]` survives `shuffle(mut w.players)`), `en_ok`, `stable` (`&w.score`, `&w.state` survive `update(mut w)`) | `fs_bad`, `en_bad` (payload reference after `set_state(mut w.state)`), `oob` | `example_fs_bad_is_ub` (use after free), `example_en_bad_is_ub` (type confusion), `example_oob_is_ub` | `example_layout_soundness_applies`, `lemma_wsc_ok` |
| `load_examples.rs` (Load) | `load_ok` (a load through `rd` after `d.damage(10)`, then a read through the loaded reference) | `load_bad_src` (a load through the killed `ring`), `load_bad_held` (a read through a load of the killed `ring`) | `example_load_bad_src_is_ub`, `example_load_bad_held_is_ub` | `example_load_soundness_applies` |
| `reentry_examples.rs` (B1+ re-entry) | `reentry_ok` (`Free d`, then `Alloc d`, a fill call with `&mut d` and `rd = &d` on the back edge) | `reentry_no_start` (no `Alloc` on the back edge), `reentry_stale` (no new binding of `rd`), for every annotation | `example_reentry_stale_is_ub` (the read through `rd` after the second `Free`) | `example_reentry_soundness_applies` |
| `path_examples.rs` (B1+ `BorrowPath`) | `path_ok` | `path_bad` (read of `ring` after `d.damage(10)`) | — (the same kill as `damage_bad`) | `example_path_ok_sound` |
| `erase_examples.rs` (B3 to B1) | the erased `en_bad` | — | — (`lub` of the run: the gap of the B1 view) | `example_erase_applies` |
| `tasks_cfg_examples.rs` (B4+) | the B4 pair on one-node CFGs (`example_acc_separated`); a pair that the held rule rejects and `separated_acc` accepts (`example_held_rejects_acc_accepts`); a parent that spawns `power_up(mut ring)`, writes `armor.hp` and reads it at the join (`example_spawn_ok`) | `pa_bad`/`pb_bad` (`example_acc_rejected`); the parent runs `d.damage(10)` while the child runs (`example_spawn_rejected`) | `example_acc_rejected` (the write races with the pending read, then the read is UB) | `example_acc_applies`, `example_spawn_applies` (a run with spawn, a child step, a parent step and the join) |
| `modular_examples.rs` (gap 4) | `body_good` (`d.rings[i].hp = 7` with `d` mutable; `example_body_good_ok`); `body_own` (a write through a borrow of an own local, then a `Free` of it, with no parameters; `example_body_own_ok`) | `body_bad` (the argument is the ring, the body writes the local `d` of the caller), for all annotations and origins | `example_body_bad_breaks_frame` (the change of `d` is not a `callee_effect`) | `example_modular_applies` |
| `rc_examples.rs` (B1rc) | `rc_cfg(true)`: a borrow through the handle `h0`, then a read of the reference while `h0` holds the object (`example_rc_ok`) | the same borrow, then `Free` of `h0` and a read of the reference, for every annotation (`example_rc_rejected`) | `example_rc_bad_has_ub` (the `Free` of the last handle, a `gc` step, then the read is UB) | `example_rc_sound` (a run with `adopt`, two `init` steps and the borrow) |
| `tasks_examples.rs` (B4) | `pa`/`pb` (`d.rings*` and `d.armor*`) | `pa_bad`/`pb_bad` (`d` and `d.rings*`; each task alone passes the checker) | `example_race_is_ub` (a data race, then a use after free) | `example_task_soundness_applies` |

## Mutation tests

Each test weakens one rule and runs Verus. The proof fails each time.
`cargo xtask verus-mutations borrowing` runs them: each mutation is a script `mutations/NAME.py` that changes
a copy of the crate in a temporary directory. The test passes only if Verus gives a
result line with at least one error, and that line is the one in the table below (the
`# EXPECT:` line of the script). A failure with no result, such as no `verus` on
`PATH` or a patch that breaks the build, does not pass. The script shows the functions
that fail. It does not change the repository, and it takes about forty minutes.

```bash
cargo xtask verus-mutations borrowing          # all mutations
cargo xtask verus-mutations borrowing b1 b4a   # some mutations
```

| Name | Milestone | Mutation | Result |
| --- | --- | --- | --- |
| `base` | Base | `strict_child` only for grandchild groups (`p.path.len() + 1 < g.path.len()`) | 448 verified, 12 errors: `lemma_kill_ring` (cfg_examples.rs), `lemma_groups` (closures.rs), `lemma_damage_states` (examples.rs), `lemma_killed_down` (multi.rs), `lemma_damage_kills_ring` (path_examples.rs), `example_own_keeps` (multi_examples.rs), `example_own_anchor` (multi_examples.rs), `lemma_call_kill` (rc.rs), `lemma_call_kill_clos` (rc.rs), `example_in_ok` (ret_examples.rs), `example_in_rejected` (ret_examples.rs) and `lemma_ptr_not_below` (soundness.rs) fail |
| `b1` | B1 | `cfg_check` checks only forward edges (`succs[j] > n`), so back edges do not join | 452 verified, 8 errors: `lemma_loop_bad_rejected` (cfg_examples.rs), `lemma_cfg_inv_along` (cfg.rs), `lemma_modular_along` (modular.rs), `example_reentry_no_start_rejected` (reentry_examples.rs), `example_reentry_stale_rejected` (reentry_examples.rs), `lemma_ctinv_step` (tasks_cfg.rs), `lemma_sinv_pstep` (tasks_cfg.rs) and `lemma_sinv_kstep` (tasks_cfg.rs) fail |
| `b2` | B2 | `clos_survivors` keeps every closure value (no kill through captures) | 455 verified, 5 errors: `example_closure_rejected` (closures.rs), `lemma_step_orgs` (modular.rs), `lemma_call1` (tasks_cfg_examples.rs), `lemma_preserve_call_ptrs` (soundness.rs) and `lemma_filt_step` (tasks_cfg.rs) fail |
| `b5a` | B5 | `instr_ok` accepts `Borrow` of any local | 458 verified, 2 errors: `progress` (progress.rs) and `cfg_progress` (progress.rs) fail |
| `b5b` | B5 | `aborts` has no `Child` case | 458 verified, 2 errors: `progress` (progress.rs) and `example_progress_abort` (progress.rs) fail |
| `b3a` | B3 | `Variant` steps are stable (`unstable(st) = st is Kid`) | 458 verified, 2 errors: `lemma_kills_facts` (layout_examples.rs) and `lemma_kills_variant` (layout_proof.rs) fail |
| `b3b` | B3 | `Read` needs no static type check (only `field_only(path)`) | 458 verified, 2 errors: `example_oob_rejected` (layout_examples.rs) and `lemma_lno_ub` (layout_proof.rs) fail |
| `b4a` | B4 | `overlap` in one direction only (`a.path.is_prefix_of(b.path)`) | 457 verified, 3 errors: `lemma_shared_overlap` (tasks.rs), `lemma_ext_overlap` (tasks_cfg.rs) and `example_held_rejects_acc_accepts` (tasks_cfg_examples.rs) fail |
| `b4b` | B4 | `task_soundness_held` without `separated(ss1, p1, ss0, p0)` | 459 verified, 1 error: `task_soundness_held` (tasks.rs) fails |
| `b1fa` | B1+ | a `Free` kills no reference (`post_free` keeps `ss.vars`) | 455 verified, 5 errors: `lemma_post_free_rd` (free_examples.rs), `lemma_free_orgs` (modular.rs), `lemma_post_free_rd_re` (reentry_examples.rs), `example_reentry_stale_rejected` (reentry_examples.rs) and `lemma_preserve_free` (soundness.rs) fail |
| `b1fb` | B1+ | `instr_ok` accepts an `Alloc` of a local that exists | 459 verified, 1 error: `progress` (progress.rs) fails |
| `b1r` | B1 (`in` form) | `ret_ok` does not need the anchor group to survive the call | 457 verified, 3 errors: `lemma_call_orgs` (modular.rs), `example_in_rejected` (ret_examples.rs) and `lemma_anchor_survives` (soundness.rs) fail |
| `b4c` | B4+ | `acc_group` has no source of `Read` (a read is not an access) | 457 verified, 3 errors: `lemma_filt_instr` (tasks_cfg.rs), `lemma_touch_ptr` (tasks_cfg.rs) and `lemma_read1` (tasks_cfg_examples.rs) fail |
| `b4d` | B4+ | `spawn_kill` without the filter (the spawn is not a mutation of the child writes) | 459 verified, 1 error: `lemma_sinv_pstep` (tasks_cfg.rs) fails |
| `b4e` | B4+ | `pstep` without the join wait | 459 verified, 1 error: `lemma_sinv_pstep` (tasks_cfg.rs) fails |
| `b1pa` | B1+ | a `BorrowPath` gives the root group (`post` drops the path) | 455 verified, 5 errors: `lemma_sel_post` (multi.rs), `example_path_ok` (path_examples.rs), `example_path_rejected` (path_examples.rs), `lemma_rc_node` (rc.rs) and `lemma_preserve` (soundness.rs) fail |
| `b3c` | B3 to B1 | the erased `Child` is a `Copy` | 458 verified, 2 errors: `lemma_erase_step` (erase.rs) and `layout_cfg_no_uaf` (erase.rs) fail |
| `b3d` | B3 to B1 | `layout_cfg_no_uaf` without `inline_srcs_ok` | 459 verified, 1 error: `layout_cfg_no_uaf` (erase.rs) fails |
| `b2c` | B2+ | `hcall_groups` has no captured groups (only `arg_groups`) | 453 verified, 7 errors: `lemma_hcall_states` (clo_examples.rs), `lemma_sel_post` (multi.rs), `lemma_removed` (rc.rs), `lemma_preserve` (soundness.rs), `lemma_eff_ok` (tasks.rs), `lemma_filt_instr` (tasks_cfg.rs) and `lemma_touch_ptr` (tasks_cfg.rs) fail |
| `b2d` | B2+ | `CopyClo` gives `cdst` the groups of `csrc` also when `csrc` is not valid | 457 verified, 3 errors: `lemma_filt_step` (tasks_cfg.rs), `lemma_clean_step` (tasks_cfg.rs) and `lemma_preserve` (soundness.rs) fail |
| `b6a` | Gap 4 | `mut_ok` accepts a `Write` through any reference (no mutable origin) | 458 verified, 2 errors: `lemma_step_frame` (modular.rs) and `example_body_bad_rejected` (modular_examples.rs) fail |
| `b6b` | Gap 4 | `modular_soundness` without `no_garbage` | 459 verified, 1 error: `lemma_modular_along` (modular.rs) fails |
| `b6c` | Gap 4 | `mut_ok` accepts a `Free` of any local (also a local of the caller) | 459 verified, 1 error: `lemma_step_frame` (modular.rs) fails |
| `b6d` | Gap 4 | `ret_org` gives the origin of the argument to an `in` result too (`up` > 0) | 459 verified, 1 error: `lemma_call_orgs` (modular.rs) fails |
| `b1ma` | B1m | a `Free` keeps a reference if one of its possible groups has another root (`post_free_m`) | 453 verified, 7 errors: `lemma_sel_post` (multi.rs), `lemma_post_w` (multi.rs), `example_join_free_rejected_m` (multi_examples.rs), `example_rc_ok` (rc_examples.rs), `example_rc_rejected` (rc_examples.rs), `lemma_tr_post` (rc.rs) and `lemma_removed` (rc.rs) fail |
| `b1mb` | B1m | `sub_m` (and `sub_w`) lets a successor give a reference fewer possible groups | 450 verified, 10 errors: `lemma_sel_sub` (multi.rs), `lemma_post_call_w` (multi.rs), `lemma_arg_sets_w` (multi.rs), `lemma_post_w` (multi.rs), `example_join_ok_m` (multi_examples.rs), `example_join_free_rejected_m` (multi_examples.rs), `lemma_sel_tr_sub` (rc.rs), `lemma_rc_node` (rc.rs), `thm_cell_moves_rc` (rc.rs) and `example_rc_ok` (rc_examples.rs) fail |
| `b1mc` | B1m | a call kills a reference only if a mutable argument kills each of its possible groups (`killed_m`) | 453 verified, 7 errors: `lemma_killed_sel` (multi.rs), `lemma_killed_mo_m` (multi.rs), `lemma_caps_killed_cov` (multi.rs), `example_own_keeps` (multi_examples.rs), `example_own_anchor` (multi_examples.rs), `lemma_killed_m_cov` (rc.rs) and `lemma_call_kill_clos` (rc.rs) fail |
| `b7a` | Rule 4 | `is_own` takes each explicit argument as the reference itself, so no explicit argument kills a reference (`killed_mo`) | 457 verified, 3 errors: `lemma_sel_post_call` (multi.rs), `example_overlap_kills` (multi_examples.rs) and `lemma_call_kill` (rc.rs) fail |
| `b7b` | Rule 4 | `ret_own` takes the first argument as the argument of the result (`ret_ok_m`) | 459 verified, 1 error: `lemma_sel_post_call` (multi.rs) fails |
| `bv1` | B2+ | `JoinClo` does not change the closure groups of the check (`post`): `cdst` keeps its old groups | 456 verified, 4 errors: `lemma_sel_post` (multi.rs), `lemma_filt_step` (tasks_cfg.rs), `lemma_clean_step` (tasks_cfg.rs) and `lemma_preserve` (soundness.rs) fail |
| `bv2` | B2+ | `JoinClo` of the check (`post`) gives `cdst` the groups of the first closure value of `cs` only | 456 verified, 4 errors: `lemma_sel_post` (multi.rs), `lemma_filt_step` (tasks_cfg.rs), `lemma_clean_step` (tasks_cfg.rs) and `lemma_preserve` (soundness.rs) fail |
| `b7c` | Wildcard sets | `down_set` holds the groups at or above the group, not below it | 457 verified, 3 errors: `lemma_killed_down` (multi.rs), `example_own_keeps` (multi_examples.rs) and `example_own_anchor` (multi_examples.rs) fail |
| `bl1` | Load | `instr_ok` accepts a load through a reference that is not valid | 455 verified, 5 errors: `example_load_bad_src_rejected` (load_examples.rs), `progress` (progress.rs), `lemma_no_ub` (soundness.rs), `lemma_filt_instr` (tasks_cfg.rs) and `lemma_call1` (tasks_cfg_examples.rs) fail |
| `bl2` | Load | `post` gives `dst` the group of `src`, not the group of `held` | 457 verified, 3 errors: `lemma_sel_post` (multi.rs), `lemma_filt_step` (tasks_cfg.rs) and `lemma_preserve` (soundness.rs) fail |
| `bl3` | Load | B1m (`instr_ok_m`) accepts a load through a reference that is not valid | 459 verified, 1 error: `lemma_sel_post` (multi.rs) fails |
| `bl4` | Load | B4+ (`acc_group`) does not count a load as an access of the group of `src` | 459 verified, 1 error: `lemma_filt_instr` (tasks_cfg.rs) fails |
| `bra` | B1rc | a witness through a handle does not need the group of the object root (`wit`) | 458 verified, 2 errors: `lemma_orig` (rc.rs) and `lemma_rc_along` (rc.rs) fail |
| `brb` | B1rc | `gc` frees an object that a handle still holds | 459 verified, 1 error: `lemma_gc` (rc.rs) fails |
| `brc` | B1rc | each step of a node can take the object away from a handle (no `fp_handle` in `plain_step`) | 459 verified, 1 error: `lemma_plain_node` (rc.rs) fails |
| `brd` | B1rc | a call with a result can give a handle a new value (no `no_cell_mut` in `plain_node_ok`) | 458 verified, 2 errors: `lemma_plain_node` (rc.rs) and `lemma_plain_node_w` (rc.rs) fail |
| `bre` | B1rc | after a borrow through a handle, the reference needs no group of the handle (`rc_node_ok`) | 458 verified, 2 errors: `example_rc_rejected` (rc_examples.rs) and `lemma_rc_along` (rc.rs) fail |
| `brf` | B1rc | the group of the handle in a witness can be its root group (no `q.len() > 0` in `wit`) | 459 verified, 1 error: `lemma_plain_node` (rc.rs) fails |
| `brg` | B1rc | `adopt` makes an object of an allocation that a local holds | 459 verified, 1 error: `lemma_adopt` (rc.rs) fails |
| `rt1` | B1rc | a call takes the object away from handle `h` if the set of a mutable argument has the root group of `h` among other groups (`lemma_cell_fp`) | 459 verified, 1 error: `lemma_cell_fp` (rc.rs) fails |
| `rt2` | B1rc | a call takes the object away from handle `h` at a shared argument with the root group of `h` (`lemma_cell_fp`) | 459 verified, 1 error: `lemma_cell_fp` (rc.rs) fails |
| `bj1` | B1 re-entry | `sub_state` does not compare the locals, so the two sides of a join can have different locals | 458 verified, 2 errors: `lemma_inv_sub` (cfg.rs) and `example_reentry_no_start_rejected` (reentry_examples.rs) fail |
| `bj2` | B1+ re-entry | `post_free` keeps the freed local in `ss.locals` | 455 verified, 5 errors: `lemma_post_free_rd` (free_examples.rs), `lemma_sel_post` (multi.rs), `lemma_post_free_rd_re` (reentry_examples.rs), `example_reentry_no_start_rejected` (reentry_examples.rs) and `lemma_preserve_free` (soundness.rs) fail |
| `cf1` | Wide closure values | a mutable captured reference of a run can be in a shared item of the cover of a wide closure value (`in_item` does not compare the flags) | 457 verified, 3 errors: `lemma_killed_cov` (multi.rs), `lemma_caps_killed_cov` (multi.rs) and `lemma_plain_node_w` (rc.rs) fail |
| `cf2` | Wide closure values | a `CopyClo` can copy a wide closure value into one that is not wide (`wide_ok`) | 458 verified, 2 errors: `lemma_post_w` (multi.rs) and `lemma_rc_along` (rc.rs) fail |
| `cf3` | Wide closure values | an `Invoke` with a result through a captured reference can run a wide closure value (`wide_ok`) | 459 verified, 1 error: `lemma_post_w` (multi.rs) fails |

## Scope and limitations

* **No stored references.** References and closure values are second-class: they live in
  variables and are never stored in the heap. This is the "no back channels" assumption
  that makes the frame of `callee_effect` valid. A `Load` reads a stored reference
  through a reference, but a variable (`held`) stands for the stored reference: the
  model does not prove that `held` is the value in the slot. The glue gives `held`
  (`weft_sema::factgen::embed::load_binding`): the variable of the value of the
  referent that the checker uses at the node, or a new parameter for a slot of the
  caller. The model itself does not prove this choice. The link checks it: the verified
  check `ir_held::held_ok` needs `held` to be the value of the last store into the cell of
  the root of `src` on each path, and `proofs/link/src/held_link.rs`
  (`thm_held_slot_trace`) proves that each run in which a load reads that cell is then a
  run of the model. The storage of a root is one cell there.
* **Abstract callee bodies.** Each theorem models a call by the most general effect
  allowed by its signature (`callee_effect`). `modular_soundness` (gap 4) shows that a
  checked body with `body_ok` gives such an effect. It needs `no_garbage` in the start
  state. A by-value parameter is not an own local at the entry: the body gets it with an
  `Alloc`. A reference of the `in` form (`up` > 0) gets no origin, so the body cannot
  change the heap through it.
* **One group per reference in B1.** At a CFG join, B1 drops a reference with different
  groups on two incoming edges. B1m (`multi.rs`) is the extension for Weft's
  `points_into` with several places: the pointer reaches one of its groups, and a kill
  of any group kills the reference. The other milestones (B3, B4, gap 4) keep one group.
* **Groups that grow in a loop.** `ring = &ring.kids[i]` in a loop gives a new group on
  each iteration, so the join drops `ring`. No summary of recursive places.
* **Closure values** can be copied (`CopyClo`), joined into one value (`JoinClo`) and
  given to a call (`CallClo`, B2+), but not stored in the heap, captured by another
  closure value, or returned by a
  call. The callee of a `CallClo` can invoke a closure argument any number of times,
  but cannot keep it: the closure values stay in the caller. A one-shot closure value
  given to a call stays valid in the caller (B1 does not model the linear use of a
  `once` value; the effects model does).
* **B3 to B1 covers use after free only.** `layout_cfg_no_uaf` lifts the B1 CFG
  theorem to B3 programs with the inline steps erased. Type confusion and accesses
  outside the layout stay with B3, which has no CFG.
* **B3 is a separate model.** It covers `Borrow`, `Field`, `Variant`, `Child`, `Copy`,
  `Read`, `Write` and `Call`. It has no closures, no CFG, no tasks, and no returned
  references (calls return nothing; the base model covers returned references). A
  callee keeps the kids of other fields at their positions in the kid list. An enum
  changes its variant only through a call with a mutable argument at the enum or an
  enclosing place (an enum assignment is such a mutation). `Read` and `Write` use field
  paths only. A fixed array with a runtime index (Weft's `step_alias`) is not modelled;
  all stable steps are exact fields.
* **B4+** has one parent and one child task. A spawn node waits while the child runs: two
  instances of one task at the same time are outside the model (Weft checks them with other
  rules, such as `twice`). The code that runs at the same time as another task has no
  `Alloc` and no `Free` (B1+): they change the locals, which the tasks share, and `inv`
  compares the checker locals with the run-time locals. So a free in the window of a task
  is not covered as a write of the root. The model has no `lends_mut`. W0405 also checks
  frees and lent places; these rules only reject more programs. `touches` counts the
  pointers that a step passes; the walk of a callee from the anchor of an `in` result is
  not in it. The facts
  `task_reads` and `task_writes` of Weft are summaries; the model uses the exact accesses of
  the child CFG (`cwrites`, `caccs`). `proofs/link/src/tasks_link.rs` links the summaries.
* **B4** has two tasks, each with a straight-line program, and the initial references of
  each task are given (the spawn arguments). It does not model the parent, spawn, join,
  or fork branches on other threads. The rule compares mutable footprints with *held*
  groups, at all program points of the other task.
* **Single-threaded steps.** B4 interleaves whole instructions. A callee effect is atomic.

## Notes for the production checker

These model rules must hold in `spec/weft.dl` and `crates/weft-check`:

1. A closure value, a handler and a continuation must be reference holders:
   `points_into(V, Path)` for each captured place. Then W0301 invalidates the value when
   a capture is invalidated, and a later call, perform or resume of it is an error.
2. A call of a closure, a perform and a resume must give `mutates_at(P, M)` for each
   mutable capture `M` (W0301 already has `performs_at(P, Cap), footprint(Cap, M)`). A
   call of a function that can perform an effect of an enclosing handler must also give
   the handler's footprint: a plain call can only touch its own mutable arguments.
3. Enum payload steps must be `unstable`. An assignment to an enum place must be
   `mutates_at(P, place)`. A write to a primitive field invalidates nothing.
4. The join keeps a reference only if it has the same place on each incoming edge, or the
   checker must use the multi-place extension above (B1m, `cfg_soundness_m`; the link
   `multi_link.rs` proves W0301 of the checker on it).
5. B4+ proves the access-based rule with spawn and join (`task_soundness_spawn`). It needs
   "spawn is a mutation" of the task writes for W0301 (`spawn_kill`).
6. The task rule of the proof (B4) is reference-based: the mutable footprint (including
   `Write` targets) of one task must not overlap any place that the other task holds a
   reference into. W0405 is access-based (`task_conflict` with `accesses`) plus "spawn is a
   mutation". That rule is more permissive. This proof does not cover it.

## Running

```bash
cargo xtask verify-crate borrowing   # needs `verus` on PATH
```

CI (`.github/workflows/ci.yml`, job `verus`) builds Verus at the revision in
`../VERUS_VERSION` and runs `cargo xtask verify`, which verifies this crate.

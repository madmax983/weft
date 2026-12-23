# Track M: language soundness in Lean 4

The Lean 4 part of the soundness proof of Weft (ADR 0018,
`docs/plan/lean-soundness.md`). Track P (`proofs/borrowing`, `proofs/effects`,
`proofs/link`) proves in Verus that the Rust checker agrees with its models. Track M
proves that the rules of the checker make a program safe: no run of the core IR of an
accepted program reaches UB (the theorem M-SAFE).

## Status

| Stage | Content | Status |
| --- | --- | --- |
| M0 | Lake project, `verify.sh` (build with no warning, word scan, axiom check), mutation table, CI job | done |
| M1 | The core IR in Lean, read from `weft ir --json`; well-formedness rules | done: the types, the reader and the round trip on the corpus (part 1); the rules V1 to V7, V10 and V17 with their proofs (part 2). The other rules come with the stage whose proof needs them. |
| M2 | The executable machine; the differential test against `weft-interp` | done: `Weft/Sem` runs the whole core IR (effects, `multi` continuations, linear values, tasks, the seeded scheduler, virtual time). `tools/diff-run.sh`: 158 of 158 compared programs give the same lines and the same end on seeds 0, 7, 42 and 1234. Out: real I/O (`FsCap.read`, `NetCap.listen`, `http.serve`; 2 programs) and 3 programs that the interpreter does not run. |
| M3 | The spec in Lean and a proved Datalog evaluator | done: `spec2lean` writes the rules of `spec/weft.dl` (`Weft/Spec/Gen.lean`); `Weft/Spec/Datalog.lean` defines the stratified model and proves that the evaluator computes it (`eval_correct`). `tools/spec-agree.sh`: the Lean model is the model of the spec runner on 3881 of 3881 corpus bodies (all derived relations). |
| M4 | The typed IR and `FactsOf` | part 1 done: `Weft/IR/Typed.lean` gives the value typing of the IR (V8, V9, assignments with operators, calls, performs) as a check and as a judgement `BodyTyped`; `typedBroken_iff` shows that they agree. `tools/ir-corpus.sh`: each of 7893 corpus bodies is typed (the check found a real hole in 6 bodies, issue #251, now fixed; `tools/typed-known.txt` lists the known failures, none now). The check rejects each of 6788 mutants. Part 2 done: `weft facts --frame` prints the IR of the facts and, for each component, its facts and the map of its IR to them; `Weft/Facts/FactsOf.lean` states the templates T-USE, T-READ, T-MOVE, T-DEAD, T-NEXT and T-GOTO of `docs/ir.md` 6.4 as requirements, with the decision procedure `missing` (`missing_eq_nil_iff`). `tools/facts-of.sh`: 107652 requirements on 3654 components of 405 corpus programs, 0 missing; the check finds the loss of 106935 of 265999 facts of the covered relations (`drop_found`). The other templates come with the stage whose proof needs them. |
| M5 | Sequential safety, no references | part 0 done: the machine is total. Each recursive function of `Weft/Sem/Machine.lean` takes fuel (`deepFuel`), so a proof can unfold it; `verify.sh` rejects a `partial def` in `Weft/Sem`, and a `repeat` or `while` loop (Lean builds them on `repeatM`, which a proof can not unfold either; the loops of the scheduler, the timers and `copyFrames` use `for _ in [0:n]` with a bound, `schedRounds`). The differential test is unchanged (158 of 158). Part 1 in progress: `Weft/Safety/Triple.lean` (Hoare triples of the machine monad: `Safe`, `Triple`, `safe_bind`; `binary_int_safe`: an operator on two integers gives a value or a fault) and `Weft/Safety/Place.lean` (the run of `evalPlace` and `readOperand` on a plain local; `evalRvalue_binary_safe`; `execStmt_assign_binary_safe`: the statement `l = op(copy l1, copy l2)` on integer locals has no UB and gives `l` a scalar; `execStmt_assign_scalar` for any scalar rvalue: a copy, a constant, `-x`, `!b`) and `Weft/Safety/Term.lean` (`goto_safe`, `switch_safe`: a `Goto` and a `Switch` on a scalar in a body with no copy region have no UB). The init analysis `Weft/IR/Init.lean` (`reach_init_ok`): `tools/ir-corpus.sh` checks it on each body with no partial move of the programs that `weft check` accepts (1223 bodies, 0 fail), and it fails 29 bodies of the rejected programs. The frame invariant `Weft/Safety/Inv.lean` (`FrameInv`: each cell is a live allocation of its own that is not kept and holds a flat value, each local with a cell in the cell state has a cell, each local in the init state holds a value of its kind): `assign_inv`, `live_inv` and `dead_inv` show that an assignment of a scalar to a whole local, `Live` and `Dead` keep it, with the cell and init states moved by the ops of the statement. `Weft/Safety/Rv.lean` (`rvKind_safe`: a copy of a scalar local with a value, a constant, `-x`, `!b` or an operator on two of them has no UB and gives a value of its kind) and `Weft/Safety/Stmt.lean` (`stmt_inv`: each statement that `stmtFrag` accepts has no UB and keeps the frame invariant). `Weft/Safety/Block.lean`: `step_at` shows that a step of the machine in a body of the scalar fragment (`Frag`: the cell and init analyses pass, each statement is of the fragment, each terminator is a `Goto`, a `Switch` on a scalar local with a value, or a `Return`) has no UB and keeps `At` (the frame invariant with the analysis states at the position of the frame), until the frame comes to a `Return`. `bodyFrag` is the check, and `weftir frag` runs it. A frame of the fragment does not unwind, so the fragment skips the cleanup blocks (`NormalOk`: no normal edge goes to a cleanup block). Part 2: `Weft/Safety/Return.lean` (`return_to_code`: a `Return` frees the own cells of the callee, gives the result to the caller's cell, and the caller goes on at its next block), `Weft/Safety/Entry.lean` (`run_mkFrame`, `run_callFn`, `entry_inv`: a call of a function item pushes a frame of the callee at its entry with the frame invariant, and only new cells are its cells; `call_step`), `Weft/Safety/Stack.lean` (`StackInv`: the top frame is `At` a body of the fragment, each frame below it waits at a call of the fragment, and no two frames share a cell; `stack_step`: a step keeps `StackInv` and has no UB, but at the `Return` of the last frame, which ends the task) and `Weft/Safety/ProgCheck.lean` (`progFragB_sound`: the check of a set of bodies closed under the calls of the fragment). Part 3: values of a shape (`Weft/Safety/VTy.lean`: `VTy` is an integer, a bool, the unit, a `String`, a `Duration`, a tuple, a struct with no linear record or an enum, with the shapes of its parts; `vtyOf` reads it from the type table; a value of a shape is data, so `dropVal` keeps the state, `run_dropVal_data`), reads of `Field` and `Variant` places (`Weft/Safety/Path.lean`: `evalPlace_path`, `readOperand_path`; a `Variant` step on another variant is a fault), tuple, struct and enum literals and `Discriminant` (`rvKind_safe`), and the text of a value (`Weft/Safety/Show.lean`: `showVal_safe`; `print_safe` and string interpolation). `tools/ir-corpus.sh` prints the counts: 221 bodies of the scalar fragment and 152 of the program fragment (15 with a call) in 1259 bodies of the accepted programs. Part 4: moves of whole locals in rvalues (`Weft/Safety/RvMove.lean`: `opKindM_step`, `rvKindM_step`: operands are read from left to right, a move leaves `.moved` in the cell and takes the local out of the init state; `assign_step` in `Weft/Safety/Stmt.lean`); 237 bodies of the scalar fragment and 168 of the program fragment (20 with a call). Part 5: the end of a task (`Weft/Safety/Task.lean`: `stack_last`: at the `Return` of the last frame a step has no UB and ends the task with no frame, in a state where no task is blocked; `task_step`: a step of a stack of the fragment has no UB, and after it the stack is of the fragment again or the task has ended). Part 6: a run of `main` (`Weft/Safety/Run.lean`: a step keeps the scheduler view, `Calm`; `quantumRound_safe`, `runQuantum_safe`, `schedRound_safe`, `runAll_safe`; with one task the deadlock branch is not reached; `runMain_safe`: if the program fragment holds the body of `main` and `main` has no parameters, `runMain` does not stop with UB). Part 7: a `Switch` on a moved integer or bool (`step_at` reads the operand with `opKindM_step`, then goes to the successor from the new state), and the statements `Uninit` and `Mention` of a whole local (`run_uninit`, `run_mention`: the state does not change). `tools/ir-corpus.sh` counts 267 bodies of the scalar fragment and 198 of the program fragment (22 with a call); `tools/ir-corpus.sh --why` (`weftir why`) prints why the other bodies are out. Nearly each body with one reason only waits for a later stage (handlers, scopes, closures, references, `Vec`, linear values). Not yet: more than one task (M10), moves in call arguments, `assert`, a write to a field, equality of aggregates, and the forms of M6 to M11 (references, closures, linear values, effects, tasks, `Vec`). |
| M6 | References and groups | part 1 in progress: shared references to whole locals in one frame (`docs/plan/lean-soundness.md` 4.4a). `Weft/Safety/Targets.lean`: `refKindOf` (the target shape of a local of type `&T`), `targets` (the locals that a reference local can point to, flow-insensitive), `freeOf` and `invalOk` (no reference with a value can point to a local that is moved, or whose cell starts or ends). The frame invariant has a `refs` field: a reference local with a value holds `.ref` to the cell of one of its targets, with a value of the target shape (`RefAt`). `Weft/Safety/RefStmt.lean`: `r = &x` and `r = copy r'` (`ref_assign_step`); `readOperand_deref` reads `(*r).f`. `weftir refs` runs the invalidation check on the corpus: 37 bodies of accepted programs with a reference local, 0 refusals. Part 2 (4.4b): a reference can also point to a cell of a frame below its frame (`RefAt`, second form); a call can give a copy of a whole reference local to a parameter of the same target shape (`ArgsTyped`, `refArg_safe`, `entry_inv`). Part 3 (4.4c): a write through a reference, `(*r).ps = rv`, to a target of a unique shape (scalars, tuples and structs of them, no enum) keeps the shape of the target cell (`valOk_set`, `deref_assign_step`); the footprint of a step lets a cell of another frame change only in this way (`Keeps`). `r = &(*r')` is a copy of the reference in `r'` (`run_reborrow`). A call argument can be a move of a whole local (a value or a reference); the arguments are read from left to right, and a move does not take a target of an earlier reference argument (`ArgsTyped` with `prot`, `mapM_read`, `move_ref_inv`). Part 4 (4.4d, steps A to D): `Vec` values own heap buffers (`Bufs.lean`, `Own.lean`, `OwnInv`); `Dead x` and the end of a frame free them (`Drop.lean`); a call of `Vec.new` is a step of the frame (`Native.lean`, `new_step`); `l = move x` of `Vec` locals (`VecMove.lean`); receivers `r = &x` of type `&Vec<T>` and calls of `Vec.push` and `Vec.len` (`Push.lean`, `push_step`, `len_step`); `Vec` results and arguments of calls (`RetOk`, `return_drop`, `Loose.lean`, `own_extend_loose`). Part 5 (4.4e): references to parts of a value, `r = &x.ps` and `r = &(*r').ps` with `Field` steps (`RefAt` with a path and a root shape, `run_ref_path`, `run_reborrow_path`); reads and writes through them use the path from the root. Part 6 (4.4f, steps A and B1): owning shapes, a tuple or a struct with a `Vec` part (`OwnOf.lean`, `FrameInv.owns`); a read of a flat part of an owning local. Literals, moves and calls of owning values wait for a shape of the elements of each buffer (M11). Counts: 336 bodies in the scalar fragment, 259 in the program fragment (54 with a call). Not yet: reads of elements (M11), reference results, writes to targets with an enum shape, references into `Vec` and into enum payloads, groups and joins, the link to the checker facts. |
| M7 | Closures and function values | part 1 in progress (4.4g): function values with no captures. Step A: a function item and a closure with no capture are data (`Data`, no buffer, no cell); a function local (`fnOf`, `FnOf.lean`) holds a function value of its sources (`fnSrcs`, `FrameInv.fns`); `l = const f`, `l = closure c()`, `l = copy l'` and `l = move l'` (`FnStmt.lean`, `fn_assign_step`). Step B1: a call of the value of a function local whose sources are function items of the fragment (`call_step_value`, `stack_call_value`, `ProgFrag.callv`); a waiting frame takes either callee (`CalleeOf`). Steps B2 and C: a call of a closure value with no capture (`run_callClosure`, `SrcBody`); closure bodies in the program fragment, with the parameters that get an argument (`parsOf`) and the analyses with no `Env` local (`envClear`, `ProgFrag.envFree`). Part 2 in progress (4.4h): closures with `Kept` captures. Step A: closure values with kept cells (`KeptOk`, `capFree`, `keptClosed`). Step B1: calls of such closures (`ViewsOk` on each frame of the stack, `views_entry`). Step B2: reads of environment fields `copy env.j` in a use, a unary or a binary rvalue (`EnvRead.lean`, `rvKindV`); the checks of the analyses skip the uses of the environment local at a statement (`envOps`, `CellsOkE`, `InitOkE`). Part 3 in progress (4.4i): captured references. Step 3a: kept captures of shared reference locals with a flat target (`EnvF`, `LocalFits`); a reference field holds a reference to a cell of a frame below (`FieldVal`, `ViewsOk.refs`, `ViewRefs`); reads `copy (*env.j).ps` and reborrows `&(*env.j).ps` (`env_ref_assign_step`); a kept reference local is not moved as an argument. Step 3b (steps 1 and 2): capture cells are not cells or buffers (`OwnInv.capC`, `capB`); fields that hold a reference to a `Vec` (`EnvF.vref`); receivers to a `Vec` of a frame below (`VRefBelow`), made by `r = &(*env.j)` (`env_vref_assign_step`), with `Vec.push` and `Vec.len` on them (`vref_target`). Step 3b (step 3): `ByRef` captures of a receiver to a `Vec`. The capture cell holds the receiver value (`CapOk` in `KeptOk`); the targets of the receiver are targets of the function local (`refEdges`), so a `Live`, a `Dead` or a move of a target is refused while the function local has a value; a call asks a value in each target of the callee local; closure aggregates with `Kept` and `ByRef` captures (`run_mkClosure_cap`, `inv_capFold`). Part 4 in progress (4.4j): function values as arguments. Step 1: the sources of a function parameter come from its type (`Tys.pars`, `withPars`, `parEdges`); an argument that copies or moves a function local (`fnArgB`, `fnArg_safe`, `FnArg`). Step 2: arguments with capture cells: a capture cell that a frame below keeps (`KeptBelow`, the first form of `CapOk`), the locals that a capture cell reads are protected (`fnProt`, `fnCaps`, `ArgCapH`). Part 5 in progress (4.4k): `ByMove` captures. Step A: a closure value owns cells (`treeBufsO`, `dropAt`). Step B: `ByMove` captures of a `Vec` (`EnvF.vec`, `vecEnv`, `OwnLoose`); a copy, an argument or a call of such a value is refused. Step C: the entry call of a closure body moves the `Vec` field (`PreMove` in `StackInv`, `EntryLoose`, `EntryArgs`, `envMove_safe`, `vecEntryB`; `Frag.entry`, `dests`, `ret`). Part 6 in progress (4.4l): `print` of environment fields (`showOkV`, `printV_safe`). Counts: 413 bodies in the scalar fragment, 300 in the program fragment (89 with a call). Next: kept function values (part 6); the caller `call (move f)()` (step C4) is deferred, as it adds no body yet. |
| M8 | Linear values and the unwinder | part 1 in progress (4.4m). Step 0: a misuse of a linear value (a consume of a value that is not live, an unwinding that meets a live linear value with no `on abort`) is UB of the machine (`linFault`, `not_safe_linFault`), so `Safe` excludes `ub_linear`; the differential runner sees no change. Step 1: linear structs (`VTy.lin`, data with a linear id) are owning locals (`linOf`); a literal `l = T { .. }` adds an entry to the linear table (`linRv_safe`, `inv_lins`, `storeOwn_inv`, `lin_assign_step`, `Linear.lean`); a linear local moves to a linear parameter (`linArg_safe`, `move_lin_inv`), and a linear result goes to a linear local (`stack_return`). Step 2: two cells do not hold the same linear id (`OwnInv.luniq`), the id of an owning local is live (`FrameInv.owns`, `LinFoot`), and `Consume` of a linear local ends a live record (`consume_step`, `kill_lin_inv`); fields of linear structs can be read. Counts: 476 bodies in the scalar fragment, 352 in the program fragment (95 with a call). The unwinder and `on abort` move to M9 (part 1, step D): in one task, only an effect abort, a failed task, a timeout or a cancel starts an unwinding. |
| M9 | Effects and handlers | part 1 in progress (4.4n). Step A: capability values (`VTy.cap`); a `handle` mark between a frame and the frame that waits below it (`Chain`, `WTerm`, `deliver_handle`); a `handle` of a handled body, with upvar locals that read cells of the site (`Handle.lean`: `run_handle`, `handle_entry`; `stack_handle`, `ProgFrag.handle`, `handleB_sound`). Step B.2: `resume` and `perform` of a `once` operation, through a capability local or an effect row, whose clause body ends its entry block with a `resume` (`stack_resume`, `stack_perform`, `FreshInv`, `Clause.lean`, `Perform.lean`). Step D (the unwinder), parts 1 to 3: a frame in chain mode at a cleanup block (`Unwind.lean`), the invariant of an unwinding (`UnwindInv.lean`: `FramesU`, `UnwInvA`; `unw_step`: each step of an unwinding before its end has no UB and keeps `UnwInvA`), and the abort of a task by a `perform` of `Fail` that no handler takes (`Fail.lean`: `FailOk`, `safe_rootOp_fail`, `fail_framesU`; the third case `UnwF` of `StackInv`; `unwEnd_safe`: the end of the task). Part 4: an unwinding on top of a stack (`UnwInvR`, `RestKeep`): a clause that returns while its continuation is fresh drops the continuation, and its parked frames unwind on the frame at the `handle` (`ClauseRet.lean`: `RetAbort`, `stack_clause_ret`, the fourth case `UnwD` of `StackInv`, `unwD_step`, `unwD_end`). The root handler of `Log` and `Clock.now` when no handler of the program takes the effect (`Root.lean`: `RootOk`, `safe_rootOp_root`, `perform_tail`; `root_step`). 368 of the 410 bodies of the program fragment have light cleanup blocks (`lightBodyB`). Counts: 669 bodies in the scalar fragment, 417 in the program fragment (105 with a call). Next: linear values and `on abort` in an unwinding (part 5), clause bodies with calls before the `resume`, upvars (step C). |
| M10 | Tasks and the scheduler | part 1 done (4.4o): a call of the native `sleep` in a program with one task. The step blocks the task with one timer (`Sleep.lean`: `sleep_step`, `sleep_wake`); the scheduler finds no ready task, moves the clock to the timer and wakes the task, so there is no deadlock (`Run.lean`: `sched_asleep`, `startQuantum_woken`, `SchedInv`). Counts: 669 bodies in the scalar fragment, 470 in the program fragment (157 with a call). Part 2 in progress (4.4p): the scheduler with N tasks (`RunN.lean`: `SchedN`, `startQuantumN`, `schedRoundN`, `runAllN`; no deadlock while task 0 is not done, `SchedN.live`); the main theorem uses it. Part 3 in progress: a `Scope` terminator is a step of the stack proof (`Scope.lean`, `stack_scope`; `Steady` lets a step push a scope). A `ScopeWait` on a scope with no child task goes on (`run_scopeWait_term`); on a scope with a child that is not done it blocks the task (`Wait.lean`, `wait_step`), and the end of a task wakes the tasks whose children are all done (`wakeWaiters_safe`, `sched_after_end`); no deadlock: a waiting task waits for a child with a larger number (`SchedN.live`). A `spawn` of a closure with no capture adds a ready child task to the scope (`Spawn.lean`: `run_spawn`, `spawn_step`, `spawn_child`; `runInv_spawn` in `RunN.lean`); the handle of the task can go into a handle local (`run_spawn_dest`, `store_tsk_inv`; `TsksAt` in the frame invariant). A `join` of the handle of a child (`Join.lean`: `join_step`; `runInv_join`, `sched_after_jwait` in `RunN.lean`) takes the result of a done child, or blocks until the child is done; a task that waits for a `join` waits for a task with a larger number, so there is no deadlock. Upvar locals are lent cells (plan doc, "Design (revised 2026-12-19)"): a scope body reads the cells of the site through its upvar locals and does not write them (`Lent.lean`, `SiteBinds.lean`). A closure can capture a capability with a `Cap` capture (a copy in a new capture cell, `inv_capStep`). A string interpolation can move its operands (`concat_step`). A function or a scope body can return a task handle (`stack_return` with `store_tsk_inv`; `deliver_drop` drops an old handle). Stage O (4.4q): the buffers of a `Vec` hold flat elements (`OwnInv.flat`); an owning local can hold a value with `Vec` parts, from a struct or tuple literal that moves whole `Vec` and owning locals into its parts, or from a move of a whole owning local (`OwnAgg.lean`: `ownD_tree`, `ownRv_step`, `store_own_inv`, `own_assign_step`); an owning value can be an argument and a result of a call (`ArgsTyped`, `RetOk`, `stack_return`); a receiver can refer to a `Vec` field of an owning local (`r = &x.f`; `VRefAt` has a path, `VecPath`; `push` and `len` go through the path, `vref_target`, `own_bufStore` with `ownD_tree_swap`). Stage U (4.4r), U1: the cells of an unwinding can hold a `Vec`, an owning value with no linear part and a closure (`UnwindVal.lean`: `run_extractLinear_cell`, `cellVal_unw`; `OwnInv.nolin`). U3: a `perform` of `Fail` that goes to the root in a program with handlers of `Fail` (`FailRoot`). U4a: a cancelled task aborts at a `checkInterrupt` (`abort_ok`, `run_checkInterrupt_cancel`). U5: a call of `with_timeout` (`Timeout.lean`: `stack_timeout`, `timeout_step`, `stack_timeout_ret`; `TimeoutCall` in `ProgFrag`, `timeoutB`): the call pushes a timeout mark and adds a timer; a fired timer adds its id to the expired ids and wakes the task (`sched_timeout`, `sched_wakeN`); at its next `checkInterrupt` the task unwinds to the mark and fails with `Fail` (`LateFire`, `UnwT`, `late_ok`). This found a bug in both machines: an old wake value stayed after a timeout fired at the start of a quantum (`stale_wake.wf`). A timeout needs each body to abort (`TmOk`). U5e: a handler of `Fail` of the program can take the `fail` of a timeout when its clause can not resume (`UnwTH`, `unwTH_end`, `TmH`; a preempted task in that unwinding is the 7th case of `TaskSt`). U5f.2b and U5f.3: the frame of an `on abort` function on its unwinding is a stack of the fragment (`Chain` base `.unwind`, `OnAbBase`, `LeafB`), and its `Return` gives the unwinding back (`OnAbRet.lean`: `stack_onab_ret`). U5f.4: the unwinder takes a live linear value out of a cell (`UnwindLin.lean`), and a step with an abort list pushes the frame of its `on abort` function (`unw_onab`, `stack_onab_push`, `push_inv`). U5f.4d: a body of an unwinding can hold a linear local whose type has an `on abort` function (`LinAbL`); a consumed linear value in a cell is dropped (`DeadV`, `run_extractLinear_dead`). U5f.6a: the body of an `on abort` function can `perform` an operation of a standard effect other than `Fail`, which the root handler takes (`OnAbT`, `RootT`, `onAbTB`). U5f.6c: an `on abort` function can call `sleep`; an outer timeout that fires at the entry of the clause of a handler of `Fail` unwinds the clause frame and the frames of its fresh continuation (`LateFresh.lean`: `UnwTF`, `late_fresh`, `unwTF_stepG`, `unwTF_stepK`). U5g.1: a cell that holds a continuation value names a continuation of the state (`OwnInv.kont`), so the cleanup statement `UnwindKont` with no fresh continuation changes nothing (`run_unwindKont_nf`, `lightStmt`). U5g.5 lite: a clause body that returns while its continuation is fresh can run past its entry block through `perform`s that the root handler takes, with forward edges only (`RetT`, `stack_fresh_root`). Stage S (4.4s): a call of `sim.run` with an `Int` seed and number of workers and a closure body of the fragment (`SimCall` in `ProgFrag`, `simB`; `Sim.lean`: `sim_step`). The call pushes a simulation with empty queues and a `sim` mark (a case of `Chain`); a return through the mark pops it (`deliver_sim`). The field `simWorker` of a task record is 0 in each state that a run reaches, so the writes of the mark change no record. `enqueue` puts a task of a simulation in a queue of the simulation (`run_enqueueS`, `enqS_qAll`; `qAll` holds the queues of the simulations): at a preempt, at a wake by a timer, at a wake at the end of a task, and for a task that a body of the simulation spawns (the record names the simulation of its parent, `pSim`, `SimTo`). U5g.6a: unwindings nest to any depth (`UnwCtx`, `CodeNest`, `chain_nest`, `chain_of_ctx`). A closure body can `perform` through a capability that it captures (`env.j` of a `Cap` capture: `CapAt`, `envCapB`, `perform_cap_run`). A `perform` of `Log` or `Clock.now` can go to a handler of the program: a clause takes it if a handler on the stack has one, or else the root handler (`RootD`, `RootAt` with `findH`, `findH_code`). U5g.7 part 1: a clause can run blocks with forward `Goto`, `Switch` and root `perform` terminators while its continuation is fresh, and resume later (`ResumeIn`, `PreRes`, `jump_at`, `stack_fresh_fwd`). U5g.7 part 2: in a program with one task, such a clause can call `sleep` with no pad; the scheduler keeps the sleeper with its fresh continuation (`SleepF`, `sleep_wakeF`, `late_sleepF`, `FreshSl`, `OneTask`). U5g.7 part 3: the sleep call can have a pad that starts with `UnwindKont` of the continuation local, in the entry block after `Live` statements, with constant arguments (`SleepPad`); `FreshInv` says that the cell of the continuation local holds the fresh continuation there (`KontCell`, `LivePre`); when an outer timeout fires during the sleep, the clause frame runs its pad (`UnwTP`), and `UnwindKont` drops the continuation and unwinds its frames in an inner unwinding on the pad frame (`PadFresh.lean`: `unwTF_stepP`, `unwTP_step`). Upvar locals in handled bodies and clause bodies (`lend_site`, `ClausesOk`, `clause_entryL`). Stage MM (4.4t), in progress: a `multi` continuation keeps its frames as a template; a `resume` copies the template (`Copy.lean`: `run_copyFrames_flat`; `CopyInv.lean`: `FrameInv.copy`), the end of the clause drops it (`DropTempl.lean`, `ReturnT.lean`), and the first and later `resume`s of a record with a flat template keep the stack invariant (`ResumeMulti.lean`: `stack_resume_multi`, `stack_reresume`). A `perform` of a `multi` operation is in `ProgFrag` (`MultiOk`, `multiOkB`): each handler of the operation has a handled body of a flat set and clause bodies with no upvar local, and the `perform` makes a `multi` record with a flat template (`stack_perform`, `FreshMulti`). A template counts only its own cells (`stripF`, `templRs`). The handled body of a template can have upvar locals, receiver locals and calls of native functions: the lent cells of a template are cells of the frames below the clause mark (`LentV`, `chain_lentG`), and a copy keeps their addresses (`FrameF.copy`). Counts: 832 bodies in the scalar fragment, 613 in the program fragment (227 with a call). Next: fresh clauses in a chain and in a suspended task (U5g.2, U5g.3), and a body that can abort and calls `sim.run` (an unwinding through a `sim` mark). |
| M11 to M12 | See `docs/plan/lean-soundness.md` | not started |

## Files

| File | Content |
| --- | --- |
| `Weft/IR/Syntax.lean` | The IR types of `crates/weft-ir`, with the same names, read from JSON. |
| `Weft/IR/Json.lean` | `parseDoc` and `roundTrip` for the JSON form of `weft ir --json`. |
| `Weft/IR/Wf.lean` | The rules V1, V2, V3, V7 (edges; `edgesOk_iff`), V4, V5, V6 (cells: a checked must annotation; `cellsOk_sound`, and `reach_uses_ok`: each use finds a cell on each path from the entry), V10 (`unwindsOk_iff`) and V17 (`dropsOk_sound`). `programWf_sound` puts them together. |
| `Weft/IR/Mutate.lean` | Changes that break a rule (a `Goto` to no block, a normal block to a cleanup block, a lost `Live`, a lost `unwind`); `weftir mutate` checks that `programWf` rejects each one. |
| `Weft/Sem/Value.lean` | The run-time values of the machine. |
| `Weft/Sem/Machine.lean` | The small-step machine (`step`, `runAll`, `runMain`). A deadlock is UB (`ub_deadlock`). |
| `Weft/Spec/Datalog.lean` | The syntax of Datalog, the stratified model (`Model`, `StratModel`), the evaluator (`Spec.eval`) and its proof: sound and complete for each round (`fire_sound`, `fire_complete`), the fixpoint (`fix_correct`), the strata (`eval_correct`). |
| `Weft/Spec/Gen.lean` | GENERATED by `cargo run -p weft-check --bin spec2lean`: the rules of `spec/weft.dl`, the strata and the arities. Do not edit. |
| `Weft/Spec/Facts.lean` | Reads `weft facts --model` and compares the Lean model of each body with the model of the spec runner. |
| `Weft/IR/Typed.lean` | The value typing of the IR: types with an environment of type arguments (`STy`), V8 (`placeTy`), V9 (`operandOk`), the typing of an assignment, a call and a perform, the judgement `BodyTyped` and the check `typedBroken` (`typedBroken_iff`). `typedMutants` gives bodies with a local of another type. |
| `Weft/Examples/Typed.lean` | Vacuity guards: the check accepts a small typed program and rejects each of its mutants. |
| `Weft/Facts/FactsOf.lean` | `FactsOf`: the frame of a component (`frame_node`, `frame_owner`, `frame_root`, `frame_reached`), the templates as requirements, the decision procedure `missing` (`missing_eq_nil_iff`), `factsOf_mono` and `drop_found`. |
| `Weft/Examples/FactsOf.lean` | Vacuity guards: the facts of a small program meet 29 requirements, and the check finds the loss of a use, a read and an edge. |
| `Weft/IR/Init.lean` | The init analysis: each read of a local finds a value on each path from the entry (`initOk`, `initOk_sound`, `reach_init_ok`), on whole locals. |
| `Weft/Examples/Init.lean` | Vacuity guards: the check passes two bodies and fails the read after a move (W0302). |
| `Weft/Safety/Triple.lean` | Hoare triples of the machine monad (`Safe`, `Triple`), the run lemmas, `checkInt_safe`, `binary_int_safe`. |
| `Weft/Safety/Place.lean` | The run of `top`, `cellOf`, `evalPlace`, `load` and `readOperand` on a plain local; `evalRvalue_binary_safe`. |
| `Weft/Safety/Term.lean` | `goto_safe` and `switch_safe` in a body with no copy region. |
| `Weft/Safety/Frame.lean` | The runs of `Live` (`run_live`: a new cell with no value) and `Dead` (`run_dead`: the cell is freed) on a plain local. |
| `Weft/Safety/VTy.lean` | The shapes of the values of the fragment (`VTy`, `ValOk`, `vtyOf`, `kindOf`), data (`Data`, `run_dropVal_data`, `data_of_valOk`). |
| `Weft/Safety/Inv.lean` | The frame invariant `FrameInv` of the fragment, and the statements that keep it (`assign_inv`, `live_inv`, `dead_inv`). |
| `Weft/Safety/Path.lean` | Places with `Field` and `Variant` steps (`projKind`, `evalPlace_path`, `readOperand_path`). |
| `Weft/Safety/Show.lean` | The text of a value (`showVal_safe`). |
| `Weft/Safety/Uses.lean` | Rvalues that only read: their init ops keep the init state; `print_safe`. |
| `Weft/Safety/RvMove.lean` | Moves of whole locals in rvalues (`rvKindM_step`). |
| `Weft/Safety/Task.lean` | The end of a task (`stack_last`, `task_step`). |
| `Weft/Safety/Run.lean` | The scheduler with one task (`runAll_safe`); `RunN.lean` has the scheduler with N tasks. |
| `Weft/Safety/Targets.lean` | Stage M6: the target shape of a reference local, its targets, the invalidation check. |
| `Weft/Safety/OwnOf.lean` | Stage M6 part 6: owning shapes (a tuple or a struct with a `Vec` part). |
| `Weft/Safety/FnOf.lean` | Stage M7 part 1: function locals (`fnOf`), their sources (`fnSrcs`) and function values (`FnVal`). |
| `Weft/Safety/FnStmt.lean` | Stage M7 part 1: the assignments that give a function local a value (`fn_assign_step`). |
| `Weft/Safety/EnvRead.lean` | Stage M7 parts 2 and 3: reads of environment fields through the view of the frame (`env_assign_step`), reads and reborrows through reference fields (`env_ref_assign_step`), and receivers from fields that hold a reference to a `Vec` (`env_vref_assign_step`). |
| `Weft/Safety/RefStmt.lean` | Stage M6: assignments to reference locals (`ref_assign_step`). |
| `Weft/Safety/RefWrite.lean` | Stage M6: writes through references (`deref_assign_step`). |
| `Weft/Safety/Rv.lean` | The rvalues of the fragment and their shapes (`rvKind`, `rvKind_safe`): copies of places, constants, operators, literals, `Discriminant`, `Concat`. |
| `Weft/Safety/Stmt.lean` | The statements of the fragment (`stmtFrag`), `print_safe` and `stmt_inv`. |
| `Weft/Safety/Block.lean` | The bodies of the scalar fragment (`Frag`, `bodyFrag`), the position invariant `At`, and `step_at`. |
| `Weft/Safety/Return.lean` | The end of a frame (`run_endFrame`), a value that comes back to a caller (`deliver_code`), and `return_to_code`. |
| `Weft/Safety/Entry.lean` | The frame that a call of a function item pushes (`run_mkFrame`, `run_callFn`), its invariant (`entry_inv`), and `call_step`. |
| `Weft/Safety/Stack.lean` | The program fragment (`ProgFrag`), the facts of the stack invariant (`StackInv0`, `Waits`, `Chain`, `Disj`), and the steps of a stack. |
| `Weft/Safety/UnwindVal.lean` | Stage U1: values of the cells of an unwinding with no linear id outside their buffers (`NoLinT`, `NoLinH`, `run_extractLinear_cell`, `cellVal_unw`). |
| `Weft/Safety/Unwind.lean` | Stage M9 step D: a frame in chain mode at a cleanup block, and the light cleanup blocks (`LightBody`, `lightBodyB`). |
| `Weft/Safety/UnwindInv.lean` | Stage M9 step D: the invariant of an unwinding (`FramesU`, `UnwInvA`) and its steps (`unw_step`). |
| `Weft/Safety/Fail.lean` | Stage M9 step D: the abort of a task by a `perform` of `Fail` (`safe_rootOp_fail`, `fail_framesU`, `UnwF`). |
| `Weft/Safety/ClauseRet.lean` | Stage M9 step D part 4: a clause that returns while its continuation is fresh (`stack_clause_ret`), and the unwinding of the parked frames on the frame at the `handle` (`UnwD`, `unwD_step`, `unwD_end`). |
| `Weft/Safety/Root.lean` | Stage M9: a `perform` of `Log` or `Clock.now` that the root handler takes (`safe_rootOp_root`, `perform_tail`). |
| `Weft/Safety/UnwindLin.lean` | Stage M10, U5f.4b: the unwinder takes the live linear values out of the cells of a frame and marks their records aborted (`run_unwindExitL`, `run_unwindValue_lin`). |
| `Weft/Safety/OnAbRet.lean` | Stage M10, U5f.3 and U5f.4c: the `Return` of an `on abort` function gives the unwinding below it back (`run_onab_return`, `stack_onab_ret`); a step with an abort list pushes the frame of the `on abort` function (`run_onab_push`, `stack_onab_push`, `unw_onab`). |
| `Weft/Safety/Copy.lean` | Stage MM: the run of `copyFrames` on flat frames (`run_copyFrames_flat`, `CopyOut`). |
| `Weft/Safety/DropTempl.lean` | Stage MM: the run of `dropFrames` on flat frames frees only own cells of the template (`run_dropFrames_flat`, `DropKeep`). |
| `Weft/Safety/CopyInv.lean` | Stage MM: flat bodies (`FlatBody`, `FlatOk`, `FlatClosed`) and the frame invariant of a copied frame (`FrameInv.copy`, `FrameF`). |
| `Weft/Safety/MultiChain.lean` | Stage MM: the frames above a mark whose handled body is in a flat set are flat code frames (`chain_flat`); the checks `flatOkB` and `flatClosedB`. |
| `Weft/Safety/KontRule.lean` | Stage MM: the static rule for the continuation local after a first `resume` (`KontRule`, `kontRuleB_sound`). |
| `Weft/Safety/ReturnT.lean` | Stage MM: the `Return` of a clause frame whose record has a template (`return_dropT`, `stack_returnT`). |
| `Weft/Safety/ResumeMulti.lean` | Stage MM: the first and later `resume`s of a `multi` record (`stack_resume_multi`, `stack_reresume`, `copy_resume`). |
| `Weft/Safety/LateFresh.lean` | Stage M10, U5f.6c: a timeout that fires at the entry of a clause with a fresh continuation (`UnwTF0`, `late_fresh`, `unwTF_stepG`, `unwTF_stepK`, `clW_vOf`). |
| `Weft/Safety/PadFresh.lean` | U5g.7 part 3: the pad of a clause frame with a fresh continuation in an unwinding after a timeout (`UnwTP`, `unwTF_stepP`, `run_unwindKont_fresh`, `unwTP_step`; `UnwTF` is `UnwTF0 ∨ UnwTP`; `framesU_perm`). |
| `Weft/Safety/Sim.lean` | Stage S: a call of `sim.run` pushes a simulation and a `sim` mark on the code frame of its body (`call_step_sim`, `stack_sim_call`, `sim_step`, `SimAdd`). |
| `Weft/Safety/Lent.lean` | Stage M10, upvar locals: a lent cell of a frame below keeps the frame invariant (`bind_inv`, `bindAll_inv`, `lendAll`). |
| `Weft/Safety/SiteBinds.lean` | Stage M10, upvar locals: `bindsFor` and `mkFrame` give each upvar local the cell of its source in the site frame (`run_bindsFor`, `cellStep_lendAll`); a new frame with these lent cells keeps the frame invariant (`lend_site`). |
| `Weft/Safety/Sleep.lean` | Stage M10 part 1: a call of the native `sleep` (`sleep_step`: the task blocks with one timer; `sleep_wake`: the value `()` goes to the frame; `SleepInv`). |
| `Weft/Safety/SleepFresh.lean` | U5g.7 part 2: a call of `sleep` in a clause whose continuation is fresh (`SleepF`, `sleep_fresh_step`, `sleep_wakeF`; an outer timeout that fires during the sleep, `late_sleepF`). |
| `Weft/Safety/Switch.lean` | Stage M10 part 2: the state after `switchTo` (`swState`), the stack of each task (`StackOf`, `TaskView`), the separation of the stacks (`Sep`), and the frame rule of a stack that does not run (`stackInv0_sw`). |
| `Weft/Safety/Sched.lean` | Stage M10 part 2: the invariant of a task that does not run (`TaskSt`, `TaskInv`: ready, woken, asleep, done, or waiting for a scope) and its frame rule (`taskInv_step`). |
| `Weft/Safety/Wait.lean` | Stage M10 part 3: a `ScopeWait` on a scope with a child that is not done blocks the task (`run_scopeWait_block`, `wait_step`, `Waited`). |
| `Weft/Safety/Spawn.lean` | Stage M10 part 3: a `spawn` of a closure with no capture: the run of the terminator (`run_spawn`, `spawnState`), the step of the parent (`spawn_step`) and the stack of the new task (`spawn_child`). |
| `Weft/Safety/Join.lean` | Stage M10 part 3: a `join` of a task handle local (`run_join_head`, `run_join_block`, `join_step`: `Joined` or `JWaited`). |
| `Weft/Safety/RunN.lean` | Stage M10 part 2: the scheduler with N tasks (`SchedN`, `RunInv`; `quantumRoundN`, `startQuantumN`, `schedRoundN`, `runAllN`; no deadlock, `SchedN.live`) and the run of `main` (`mainProg_safe`, `runMain_safe`). |
| `Weft/Safety/Perform.lean` | Stage M9: `perform` (`stack_perform`), the stack invariant `StackInv`, and `stack_step`. |
| `Weft/Safety/Handle.lean` | Stage M9: the run of a `handle` (`run_handle`) and the invariant of the handled body at its entry (`handle_entry`). |
| `Weft/Safety/ProgCheck.lean` | The check of the program fragment (`progFragB`, `progFragB_sound`). |
| `Weft/Examples/Datalog.lean` | Vacuity guards: the evaluator gives a model with recursion and negation, and refuses a spec that is not range restricted or not stratified. |
| `Main.lean` | The tool `weftir` (`weftir read FILE...`, `weftir run FILE [--seed N] [--workers N] [--quantum N]`, `weftir spec FILE...`, `weftir typed FILE...`, `weftir factsof FILE...`). |
| `cargo xtask lean-syntax` | Checks that each Lean IR type has the variants or fields of its Rust type. |
| `cargo xtask spec-agree` | The third checker: the Lean evaluator against the spec runner on the facts of each corpus program (`weftir spec`). |
| `cargo xtask diff-run` | The differential test: each corpus program with `main` on `weft run` and on `weftir run` (one worker, a large quantum, `--seed`). |
| `cargo xtask ir-corpus` | Runs `weft ir --json` on each corpus program and reads the result with `weftir` (a round trip: no field is lost), checks the rules, the mutations and the value typing (`weftir typed`). |
| `cargo xtask facts-of` | `FactsOf` on the corpus: `weft facts --frame` on each program, then `weftir factsof`. |
| `tools/typed-known.txt` | The bodies that break the value typing because of a known issue. The script fails if one of them passes. |
| `Weft/Util/Assoc.lean` | Finite maps as association lists, with the lemmas of `get?` after `set` and `erase`. The machine of M2 uses them. |
| `THEOREMS` | The theorems that the axiom check reads. |
| `mutations/` | The mutation table (`run.sh`). |

## Rules (ADR 0018, decision 8)

- No `sorry`, `admit`, `native_decide`, `implemented_by`, `unsafe`, and no `axiom`
  declaration. `cargo xtask lean-verify` scans the sources.
- Each theorem in `THEOREMS` depends only on `propext`, `Quot.sound` and
  `Classical.choice`. `cargo xtask lean-verify` runs `#print axioms` on each one.
- No warnings: `lake build --wfail`.
- Mathlib is allowed (decision of Mark, 2026-12-05). A stage adds it to `lakefile.toml`
  when its proofs need it.

## Verify

Install [elan](https://github.com/leanprover/elan). It reads the pinned toolchain from
`lean-toolchain`. Then:

```bash
cargo xtask lean-verify        # build, word scan, axiom check
cargo xtask lean-mutations     # the mutation table
cargo xtask lean-syntax        # the Lean IR types follow crates/weft-ir
cargo xtask ir-corpus          # the IR of the corpus into Lean
cargo xtask spec-agree         # the Lean evaluator against the spec runner
cargo xtask facts-of           # FactsOf on the facts of the corpus
cargo xtask diff-run --seed 7  # the Lean machine against the interpreter
cargo xtask ci lean            # all steps of the CI job
```

`cargo xtask verify` checks the Lean proofs too. In CI the job `lean proofs` checks
them, and the Verus job runs `cargo xtask verify --no-lean` so that it does not check
them a second time.

## Mutation table

| Row | Change | Caught by |
| --- | --- | --- |
| m0a | a proof is `sorry` | `lake build --wfail` |
| m0b | a proof uses a new axiom (word scan off) | the axiom check |
| m0c | an `axiom` declaration | the word scan |
| m0d | a wrong statement | `lake build` |
| m1a | the V3 check forgets cleanup blocks | `edgesOk_iff` |
| m1b | the cell check does not check the successors | `cellBlockOkB_sound` |
| m1c | the V17 check forgets the `Deref` | `dropsOk_sound` |
| m3a | matching a bound variable does not compare its value | `matchTerm_sound` |
| m3b | a negated atom does not read the lower relations | `fire_sound` |
| m3c | the fixpoint stops with no check that a round adds nothing | `fix_correct` |
| m3d | the join skips the last candidate of each atom | `joinFold_complete` |
| m4a | the typing of `Assign(p, Use o)` accepts each operand type | the guards in `Weft/Examples/Typed.lean` |
| m4b | the statement check forgets the typing of an assignment | `stmtBroken_none` |
| m4c | the V9 check finds no broken operand | `operandsBroken_none` |
| m4d | the terminator check forgets the typing of a call | `termBroken_none` |
| m4e | T-READ asks for no read | the guards in `Weft/Examples/FactsOf.lean` |
| m4f | T-NEXT asks for no edge | the guards in `Weft/Examples/FactsOf.lean` |
| m4g | `missing` keeps the met requirements | `missing_eq_nil_iff` |
| m5a | a function of the machine is a `partial def` | the check of `lean-verify` that the semantics is total |
| m5q | the scheduler loop of the machine is a `repeat` loop | the check of `lean-verify` that the semantics is total |
| m5b | a division by zero is UB, not a fault | `binary_int_safe` |
| m5c | a move does not end the value of the local | the guard in `Weft/Examples/Init.lean` |
| m5d | the init check skips the reads of a terminator | the guard in `Weft/Examples/Init.lean` |
| m5e | `Dead` frees the cell, but the local keeps it | `run_dead`, `dead_inv` in `Weft/Safety/` |
| m5f | `<` on two integers gives an integer | `binary_kind` in `Weft/Safety/Rv.lean` |
| m5g | a `Goto` enters its block at the second statement | `goto_post`, `step_at` in `Weft/Safety/Block.lean` |
| m5h | a value that comes back to a caller leaves its `pending` set | `deliver_code`, `return_to_code` in `Weft/Safety/Return.lean` |
| m5i | a call of a function item does not make the caller wait for the result | `run_callFn` in `Weft/Safety/Entry.lean` |
| m5j | a new frame gets no cell for its result | `run_mkFrame` in `Weft/Safety/Entry.lean` |
| m5k | a new frame starts at block 0, not at the entry block of its body | `run_mkFrame` in `Weft/Safety/Entry.lean` |
| m5l | a `Variant` step on an enum of another variant is UB, not a fault | `evalPlace_path` in `Weft/Safety/Path.lean` |
| m5m | a tuple literal gives its parts in reverse order | `rvKind_safe` in `Weft/Safety/Rv.lean` |
| m5n | the text of a duration is UB | `showVal_safe` in `Weft/Safety/Show.lean` |
| m5o | a string interpolation gives an integer | `rvKind_safe` in `Weft/Safety/Rv.lean` |
| m5p | a move of a local does not end its value in the init state | `opKindM_step` in `Weft/Safety/RvMove.lean` |
| m5r | the result of the last frame is UB, not the end of the task | `stack_last` in `Weft/Safety/Task.lean` |
| m5s | a preempted task is not put back in its run queue | `Weft/Safety/Run.lean` |
| m5t | the check accepts a `Switch` on an operand of any shape | `step_at` in `Weft/Safety/Block.lean` |
| m5u | the check accepts a `Mention` of a local with no cell | `Weft/Safety/Stmt.lean` |
| m6a | `r = &x` does not ask that `x` has the target shape of `r` | `Weft/Safety/RefStmt.lean` |
| m6b | `Dead x` does not ask that no reference with a value can point to `x` | `Weft/Safety/Stmt.lean` |
| m6c | a move does not ask that no reference with a value can point to the local | `Weft/Safety/RvMove.lean` |
| m6d | a reference argument does not ask that the parameter has the target shape of the reference | `Weft/Safety/ProgCheck.lean` |
| m6e | an enum shape counts as a unique shape for a write through a reference | `Weft/Safety/Inv.lean` |
| m6f | a write through a reference does not ask that the value has the shape of the part | `Weft/Safety/RefWrite.lean` |
| m6g | `r = &(*r')` does not ask that the targets of `r'` are targets of `r` | `Weft/Safety/RefStmt.lean` |
| m6h | a move of a value argument does not ask that the local is not a target of an earlier reference argument | `Weft/Safety/Entry.lean` |
| m6i | a reference argument does not ask that the reference local is not a target of an earlier reference argument | `Weft/Safety/Entry.lean` |
| m6j | `Vec.push` does not ask that each target of the receiver has a value | `Weft/Safety/ProgCheck.lean` |
| m6k | `r = &x` for a receiver `r` does not ask that `x` is a Vec of the element type of `r` | `Weft/Safety/VecMove.lean` |
| m6l | a call whose result is a `Vec` does not ask that the destination local is a `Vec` | `Weft/Safety/ProgCheck.lean` |
| m6m | a `Vec` argument of a call does not ask that no receiver with a value points to the moved local | `Weft/Safety/ProgCheck.lean` |
| m6n | a value moved out for a call argument keeps its buffers in its cell (the cell does not hold `.moved`) | `Weft/Safety/Loose.lean` |
| m6o | `r = &x.ps` with a non-empty path does not ask that the shape of `x` is unique | `Weft/Safety/RefStmt.lean` |
| m6p | `r = &(*r').ps` with a non-empty path does not ask that the target shape of `r'` is unique | `Weft/Safety/RefStmt.lean` |
| m6q | `r = &(*r').ps` does not ask that the part has the target shape of `r` | `Weft/Safety/RefStmt.lean` |
| m6r | a read of a part of an owning local takes a shape that is not the shape of the part | `Weft/Safety/Rv.lean` |
| m7a | a constant function goes to a function local that does not have it as a source | `Weft/Safety/FnStmt.lean` |
| m7b | a kept capture of a local of another kind than the field of the environment | `Weft/Safety/FnStmt.lean` |
| m7c | a move of a function local that a reference with a value can point to | `Weft/Safety/FnStmt.lean` |
| m7d | the program check does not compare the operands of a closure aggregate with the captures | `Weft/Safety/ProgCheck.lean` |
| m7e | a call of the value of a function local that has no value | `Weft/Safety/ProgCheck.lean` |
| m7f | a call of a closure value checks the body that made the closure, not its own body | `Weft/Safety/ProgCheck.lean` |
| m7g | a call of the value of a function local whose item gives a result of another kind | `Weft/Safety/ProgCheck.lean` |
| m7h | the annotations of the program check give a cell to the environment local of a closure body | `Weft/Safety/ProgCheck.lean` |
| m7i | a callee with an upvar local | `Weft/Safety/ProgCheck.lean` |
| m7j | the result local of a callee is its environment local | `Weft/Safety/ProgCheck.lean` |
| m7k | the arguments of a call go to the list of parameters with the environment local in it | `Weft/Safety/Entry.lean` |
| m7l | a Live of the environment local of a closure body | `Weft/Safety/Stmt.lean` |
| m7m | `Dead x` while a local with a value can hold a closure that captures `x` | `Weft/Safety/Stmt.lean` |
| m7n | `Live x` while a local with a value can hold a closure that captures `x` | `Weft/Safety/Stmt.lean` |
| m7o | the init annotation of a block can drop a captured local of a closure value | `Weft/Safety/Block.lean` |
| m7p | a closure aggregate with a capture mode that the operand does not fit | `Weft/Safety/ProgCheck.lean` |
| m7q | a kept capture of a local with no value | `Weft/Safety/FnStmt.lean` |
| m7r | a move of a local that a closure aggregate of the body captures | `Weft/Safety/RvMove.lean` |
| m7s | a call of a closure value that runs a body of another closure (the capture cells do not fit its environment) | `Weft/Safety/ProgCheck.lean` |
| m7t | a call of an item whose body has environment fields (no capture cell for them) | `Weft/Safety/ProgCheck.lean` |
| m7u | a call of a closure value with an argument that moves a captured local (a view cell with no value) | `Weft/Safety/ProgCheck.lean` |
| m7v | a read of environment field j with the kind of field 0 | `Weft/Safety/EnvRead.lean` |
| m7w | a read of a field of a local that is not an environment local, as a read through a view | `Weft/Safety/EnvRead.lean` |
| m7x | a kept capture of a reference local for a reference field with another target shape | `Weft/Safety/FnStmt.lean` |
| m7y | a move of a kept reference local as an argument (its cell is a view cell of a closure) | `Weft/Safety/ProgCheck.lean` |
| m7z | a reborrow of a field of a shared target through a reference field of the environment | `Weft/Safety/EnvRead.lean` |
| m7za | a read through a reference field of the environment with the target shape, not the shape of the part | `Weft/Safety/EnvRead.lean` |
| m7zb | a call of a function local does not ask a value in each target of a kept receiver | `Weft/Safety/ProgCheck.lean` |
| m7zc | a kept capture of a field that holds a reference to a Vec accepts any local | `Weft/Safety/FnStmt.lean` |
| m7zd | Vec.push moves a kept receiver (a closure value keeps its cell) | `Weft/Safety/ProgCheck.lean` |
| m7ze | a receiver from a field of the environment that does not hold a reference to a Vec | `Weft/Safety/EnvRead.lean` |
| m7zf | a ByRef capture of a receiver that a kept cell holds | `Weft/Safety/FnStmt.lean` |
| m7zg | a ByRef capture moves a receiver that a reference with a value can point to | `Weft/Safety/FnStmt.lean` |
| m7zh | a ByRef capture whose targets are not targets of the function local | `Weft/Safety/FnStmt.lean` |
| m7zi | a call of a function local does not ask a value in each of its targets | `Weft/Safety/ProgCheck.lean` |
| m7zj | a copy of a function local whose targets are not targets of the destination | `Weft/Safety/FnStmt.lean` |
| m7zk | closure operands that move one local twice | `Weft/Safety/FnStmt.lean` |
| m7zl | a function argument whose sources are not sources of the parameter | `Weft/Safety/ProgCheck.lean` |
| m7zm | the later arguments of a call may move a local that a capture cell of a function argument reads | `Weft/Safety/ProgCheck.lean` |
| m7zn | a function argument that moves a function local that a reference can point to | `Weft/Safety/ProgCheck.lean` |
| m7zo | a function argument with no value | `Weft/Safety/ProgCheck.lean` |
| m7zp | a function argument that moves a local that an earlier argument protects | `Weft/Safety/ProgCheck.lean` |
| m7zq | a function argument whose capture cell can point to a Vec local with no value | `Weft/Safety/ProgCheck.lean` |
| m7zr | a function argument whose kept receiver can point to a Vec local with no value | `Weft/Safety/ProgCheck.lean` |
| m7zs | the protected locals of a function argument leave out the kept locals | `Weft/Safety/Entry.lean` |
| m7zt | a ByRef capture of a Vec field or a ByMove capture of a field that is not a Vec (the capture mode does not match the field) | `Weft/Safety/ProgCheck.lean` |
| m7zu | a copy of a function local whose closure value can own a Vec (two cells own its buffers) | `Weft/Safety/FnStmt.lean` |
| m7zv | a function argument whose closure value can own a Vec | `Weft/Safety/ProgCheck.lean` |
| m7zw | a call of a function local whose closure value can own a Vec | `Weft/Safety/ProgCheck.lean` |
| m7zx | the entry call moves an environment field that is already moved | `Weft/Safety/ProgCheck.lean` |
| m7zy | the entry call gives a Vec field to a parameter of another element type | `Weft/Safety/ProgCheck.lean` |
| m7zz | the entry block of a body with a Vec field can run statements before the call | `Weft/Safety/ProgCheck.lean` |
| m7zza | a block can jump back to the entry block of a body | `Weft/Safety/Block.lean` |
| m7zzb | a call result can go into an environment local | `Weft/Safety/Block.lean` |
| m7zzc | the return local of a body can be an environment local | `Weft/Safety/Block.lean` |
| m7zzd | a call outside the entry block can move a Vec field of the environment | `Weft/Safety/ProgCheck.lean` |
| m7zze | print shows a field of the environment of a kind that is not flat | `Weft/Safety/EnvRead.lean` |
| m8a | a misuse of a linear value is a fault, not UB | `not_safe_linFault` in `Weft/Safety/Triple.lean` |
| m8b | a literal of a linear struct does not ask that the operands have the shapes of the fields | `linRv_safe` in `Weft/Safety/Linear.lean` |
| m8c | a linear local can have a `Vec` field, so its value is not data | `flat_of_linOf` in `Weft/Safety/OwnOf.lean` |
| m8d | a linear argument can go to a parameter of another shape | `argsTypedB_sound` in `Weft/Safety/ProgCheck.lean` |
| m8e | a linear argument can be a local that a reference with a value points to | `argsTypedB_sound` in `Weft/Safety/ProgCheck.lean` |
| m8f | the result of a call can go to a linear local of another shape | `retB_sound` in `Weft/Safety/ProgCheck.lean` |
| m8g | `Consume` of a local that is not linear is in the fragment | `stmt_inv` in `Weft/Safety/Stmt.lean` |
| m8h | `Consume` of a linear local with no value (a second `Consume`) is in the fragment | `consume_step` in `Weft/Safety/Linear.lean` |
| m8i | the init analysis keeps the value of a local after `Consume` | `initOps_consume` in `Weft/Safety/Stmt.lean` |

## The JSON form of the IR

`weft ir --json FILE` prints the whole program and its type table as one JSON
document (`crates/weft-ir/src/json.rs`, version 3, with the profile flag `no_runtime` and the user `extern fn` items `user_externs`). The form is the default form of
`serde`, which is also the form of the `FromJson` that Lean derives for a constructor
with unnamed fields. The source origins are not in it. A change of the IR types
needs the same change in `Weft/IR/Syntax.lean`; `cargo xtask lean-syntax` and the round
trip of `cargo xtask ir-corpus` find a difference.

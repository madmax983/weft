//! The proof certificates of `weft check` on the corpus (track P, gap 1
//! and stage L4): `weft_check::proof::coverage`, as `--proof-coverage` and
//! `--require-proof` run it.
//!
//! Two rules:
//!
//! 1. No disagreement: no body passes W0301 in the checker but fails the
//!    embedding check on its mirror, and no body passes the effects rules
//!    in the checker but fails the effects check on its mirror.
//! 2. A ratchet: the count of proved bodies (for each certificate and for
//!    both) and of proved functions must not go below the counts that this
//!    file records. When a change proves more bodies, increase the counts.
//! 3. A ratchet on the soundness gap: the count of bodies with no proof
//!    whose function the checker accepts must not grow
//!    (`weft_check::proof::GapClass`). A body with no proof counts as
//!    correctly refused only when the checker reports an error in its own
//!    function. When a change closes a part of the gap, decrease the count.

#![allow(clippy::unwrap_used, clippy::expect_used)]

use std::fs;
use std::path::Path;

use weft_check::check_source;
use weft_check::proof::{coverage, Cert, GapClass};
use weft_sema::Options;

/// The bodies of the corpus with a borrowing proof, at the last count. Plan
/// stage DEADCAP (a perform through a capability whose handler ended stops
/// the run, ADR 0017) brought in the bodies with a run outside the handler
/// of a capture. Chains of children, elements of a collection, copies that
/// the mirror does not follow and a choice of borrows of a result brought
/// in 29 more (`docs/plan/core-ir.md` 6). Loops over the elements of a
/// buffer (an iterator is a borrow of the elements, and an element is a
/// copy of the iterator) brought in 25 more. A load of a reference that a
/// referent holds (`EmbedInstr::Load`) brought in 23 more. Borrows through
/// an `Rc` handle (B1rc, `proofs/borrowing/src/rc.rs`) brought in more; a
/// body that moves a handle that it borrows through is outside (B1rc has no
/// move of a handle). The re-entry of a `multi` resume (the copied locals
/// start again on the re-entry edge), the result of a `perform`, the binding
/// of a moved reference at the `Copy` node and the write of a whole local into
/// a version of its part brought in 62 more. A join of versions of a part
/// (a copy of the bound version on each edge into the join), the value of a
/// `handle` or a `scope` at `Exit`, `PostValue` and `AbortValue`, and the
/// result of a `resume` brought in 22 more. The check of the held references
/// (`ir_held::held_ok`) moved one body out: `element_ref_ok` of program 179,
/// whose slot `v.push(..)` stores into (the mirror has no instruction for
/// what a callee stores). A capture with more places where the mirror holds
/// with the change of each place brought in 6 more. Split sides as the group
/// of the elements and inline fields as groups of their own (fine labels)
/// brought in 19 more. The local form of R-RT-TASK (the `sim.run` block of
/// `in_sim` of program 198) brought in 3 more. A one-place wildcard step
/// as a wildcard step, where the mirror holds with it, brought in 9 more.
/// A new `CallRet` before the `Ret` node of a call that a `multi` resume
/// runs again brought in one more (`102_wild_instances` `bump`). The
/// references that a callee frame holds across a `multi` row (bound at the
/// `Ret` node of the call), with new references of a call through the
/// referent of a reference parameter or through an `Rc` handle, brought in
/// 5 more. A move of an `Rc` handle that the body borrows through, at a call
/// with a mutable argument that is a reference to the handle itself
/// (`fp_handle` of B1rc), brought in 3 more.
/// The invalidations of a larger change of B1 in the `gen` facts of the
/// mirror (`coarse_gens`: two places below one wildcard group, a change of
/// one place of a reference with more places, a capture with more places)
/// brought in 17 more.
/// A new parameter for a value with no reference of the body (an aggregate
/// of constants or untracked locals, a function constant) and a part of a
/// local as an operand of an aggregate brought in 5 more.
/// A call result into a local that the body starts, as a borrow of each
/// group at each depth (`descend`), brought in 4 more.
/// A load of a slot that no used variable holds, at a node with other
/// references (a new parameter as the held reference), brought in 4 more.
/// A store through a dereference that a later node reads, as a copy of the
/// stored reference, brought in one more (`154_unset_nested`
/// `new_box_set`).
/// The split of the facts that the check reads (`driver::merged`: the copy
/// facts of stage R0k-c1 for a function whose `ir` facts are not full)
/// brought in 3 more (`63_suspension` `fresh_in_closure_after`), and
/// program 271 brought in 9 more.
/// A copy of a whole local into a closure value from its closure part
/// (`whole_clo_copy`) brought in one more (`113_returned_closures`
/// `wrap_of`).
/// A run of a closure value that gets the closure values that its `Kept`
/// captures read brought in 4 more (`220_nested_known_refs`,
/// A binding at the `FrameEnd` node of a call that stores into the referent
/// of a parameter brought in one more (`165_store_through_held_ref`
/// `param_no_change`).
/// A `Copy` node of a `multi` resume that makes a closure value of the
/// frame again (`copy_clo_binds`, with `ir_refine::spec_quiet` for a node
/// before a kill with no use) brought in one more (`189_indirect_pass_on`
/// `caller_multi_pass_on_ok`).
/// Makers of one closure family that capture the references of all of them
/// brought in 5 more (`100_loop_chains` `fn_chain_clean`, `task_chain` and
/// `task_chain_clean`, `111_late_capture` `late_fn_before`, and body 1 of
/// `60_jumps` `closure_returns_closure`).
/// A borrow through a copied `Rc` handle at a `Copy` node, with no mirror
/// variable for a reference that no node invalidates, brought in one more
/// (`199_rc_across_row` `own`).
/// A function item as a closure value with no captures brought in one more
/// (`113_returned_closures` `field_of`).
/// A move of a whole local whose references point behind its `Box` as a
/// new borrow of the destination brought in one more (`154_unset_nested`
/// `move_set`).
/// A variable of a closure body with no use at a run and no `gen` fact in
/// the body, with no mirror variable, brought in 4 more (body 1 of
/// `116_rc_stores` `closure_param_group`, `closure_param` and
/// `closure_param_hof`, and of `117_late_nested` `part_after`).
/// An aggregate with more operands that hold references as a choice of
/// copies brought in 2 more (`107_held_refs` `tuple_scalar`,
/// `186_recursive_list_loop` `refs_before`).
/// A load through a `Box` or an `Rc` handle as a copy of the variable of
/// the owner brought in 3 more (body 2 of `177_o3_5_field_closure_tasks`
/// `ok_boxed_struct` and `bad_boxed_struct`, `176_unknown_runs`
/// `made_in_rc`).
/// The test of a variant of a `Kept` capture as a borrow of the place of
/// the maker brought in 4 more (body 2 of `177_o3_5_field_closure_tasks`
/// `ok_opt_field` and `bad_opt_field`, of `132_scope_escape` `in_option`,
/// body 1 of `130_task_locals` `task_reads_kept`).
/// A version of a part of a parameter at the entry as a parameter brought
/// in one more (`73_immovable` `param_frame_set`).
/// An `Rc` handle in a field of a root, a handle local with no handle
/// place, and the outer handle of `Rc<Rc<T>>` as handles of B1rc brought
/// in 3 more (`33_rc_deps` `group_ret_s` and `receiver_field`,
/// `184_rc_handle_copy` `main`).
/// Program 272 (a clause that moves a value of the site only on some paths)
/// brought in its 25 bodies.
/// A closure value in a part of a local that a `Kept` capture reads, not
/// captured by the maker, brought in 3 more (`177_o3_5_field_closure_tasks`
/// `ok_field_assigned` and `bad_field_assigned`, `71_closure_modes`
/// `rc_assigned_to_field`).
/// A call that changes only some places of a mutable argument with more
/// places, as new mutable references to the changed places, brought in one
/// more (`165_store_through_held_ref` `no_change`).
/// Starts of their own for each set of edges into a `Copy` node (the
/// locals differ at the join) brought in 2 more (`221_kont_rows` `rest_ok`
/// and `rest_bad`, body 0).
/// A binding right after a call that changes the root of a load brought in
/// one more (`179_r3rt2_match_through_ref` `element_ref_ok`).
/// A copy whose groups have roots that start after it, bound late (right
/// before the first node that reads or changes the value), brought in one
/// more (`117_late_nested` `main`).
/// A new make of a closure value right before each run, for a closure value
/// that captures a reference with more places, brought in 2 more
/// (`111_late_capture` `late_ref_valid`, `117_late_nested` `nested_valid`).
/// A version of a closure variable for each list of captures of its makers
/// brought in one more (`132_scope_escape` `replaced`).
/// Program 273 (a clause that moves a value of the site and binds a new
/// value to it) brought in its 39 bodies. Its cases of clauses that a
/// callee runs zero times or more than once brought in 24 more. Its cases
/// of a callee that performs in a handled body brought in 8 more. Its cases
/// of the order of the operations at a call and of callees that do not
/// return brought in 28 more. Its cases of new values at a run node and of
/// code of a clause after its `resume` brought in 20 more. Its cases of a
/// clause that gives `t` an empty value or a new value of a value that was
/// `None` or moved brought in 8 more. The abort from `Ret` of a call whose
/// callee fails after the runs, and its cases of program 273, brought in
/// 12 more, and the callees of its case of a perform in a call 6 more.
/// The abort rule that reads `unwound_at` (W0602), and its cases of
/// program 273, brought in 9 more. The later runs at `Main` and the runs
/// of a handler that does not serve each operation of a call, with their
/// cases of program 273, brought in 20 more. The count after the programs
/// 274 to 283 is 5318 (program 283, a clause that moves a value of the site
/// while its parameter points into it, has 28 bodies). The glue of the
/// writes into a variant payload and of the results through an `Rc` handle
/// brought in one more: 5319. The count after the programs 284 to 294 is
/// 5427. Program 295, the runs of a handler that passes an operation on to
/// a handler outside it, brings in 43 more: 5470. Program 297 (a local
/// handler with a `multi` operation and a clause that stops an abort) brings
/// in its 27 bodies: 5497. Program 299 (a clause that renews a moved
/// value, ADR 0026) brings in 37 more: 5534.
/// Program 308, a closure body or a clause body that reads a captured
/// reference and then gives it a new value, brings in 14 more: 5548.
/// Program 309 (a run of a closure rebinds a captured reference that the
/// maker reads after the call) brings in 16 more: 5564.
/// Program 300 (a `once` operation of a handler with a `multi` operation,
/// `performs_once_at`) brings in 27 more: 5591.
/// Program 310 (a direct perform of the `multi` operation of a mixed
/// local handler) brings in 26 more: 5617.
/// Program 311 (a clause of a `multi` operation that can fail) and the
/// programs of main since the last count bring the count to 5693.
/// The programs 298, 320 and 321 (values through carriers) give the last
/// count.
/// The programs 296, 298, 301 to 307 and 320 (values through carriers, closures
/// and handlers) give the last count.
/// Program 363 (runs of a closure that a closure gives back) brings in 25
/// more: 6315.
/// Program 312 (a failure of a clause that lands at a local handler)
/// brings in 34 more: 6349.
/// and handlers) bring the count to 6290. A result after a run of a function
/// value of the arguments (`call_rets`, `183_no_ir_callee` `keeps_a_change`)
/// gives the last count.
/// A case of program 305 (a list with one of two closures) brings in 3
/// more: 6353.
/// More mirror glue (the bindings that a run of another body gives,
/// merged captures, joins of kept values and task results) brings in
/// 6 more: 6359.
/// Programs 364 and 365 (function parameters that run in tasks) add 49.
/// The mirror glue of the last carried values (`clo_refs`, `fn_tasks` and
/// more) brings in 4 more bodies of these programs: 6412.
/// The retries of the enum payloads bring in 2 more: 6414.
/// Program 367 (wide closure values: closure lists that hold themselves,
/// and makes of one closure with other captures) brings in 17 more: 6431.
/// Program 370 (results with a wildcard group of the object of an `Rc`
/// handle, a borrow through the handle at each depth) brings in 7 more:
/// 6438.
/// Program 366 (new values of captured references in a closure body and
/// in a closure from a callee) adds 17: 6431.
/// Program 369 (a captured reference that a closure body rebinds and then
/// reads) adds 16, 8 of them with the write of a `Kept` capture as a
/// binding: 6447.
/// The merge of programs 366 to 370 (track P): program 368 (a clause in
/// a loop that renews a value) brings in 12, 367 and 370 bring in 24, and
/// 366 and 369 bring in 33: 6483. The `main` of program 368 no longer runs
/// its bad case, so its closure body goes: 6482.
/// Program 371 (versions of enum values with other places) adds 21, and
/// its glue (wider copies, wide closure families with makers, tails with
/// no reference) brings in 2 more: 6505.
/// The programs 341 to 345 (callbacks that tasks keep or run) add 83.
/// The programs 346 to 348 (returned closures and callbacks that keep a
/// reference) add 95.
/// The program 349 (places that are gone at a later run) adds 29.
/// The merge of track P with main (programs 341 to 349), the new cases
/// of program 366 (`swapped_element` and three bad cases), and a binding
/// at the last end of a variable of a made closure after a run
/// (`foreign_ref_binds`): 6714.
/// Program 372 (values that a clause or a closure stores) adds 28: 6533.
/// The merge of program 372 (track P) with the count above: 6742.
/// The programs 373 and 374 (references of a copied frame) add 31.
/// The merge of programs 373 and 374 (main) with the count above: 6773.
/// The program 375 (a closure that stores a plain function value) adds 17.
/// The merge of program 375 (track P) with the count above: 6790.
/// The program 377 (the bindings of the copy of a frame) adds 11: 6801.
/// The programs 380 and 381 (references into an `Rc` object that code of a
/// caller changes) add 42.
/// The program 383 (the frames that a callee runs) adds 8.
/// The program 382 (a clause moves a part of a value) adds 30.
/// The program 397 (a clause reads a local of an ended frame) adds 26.
/// The program 408 (functions as values that give a local) adds 22.
/// The program 409 (structs with a reference into themselves) adds 18.
/// The program 393 (two places of a function that are one place) adds 61.
/// The program 394 (one value with two references into one place) adds 33.
/// The program 395 (a clause runs a function after its `resume`) adds 40.
/// The programs 390 (slice methods) and 396 (kept callbacks) add 55.
/// The program 376 (a closure that gives a captured reference to an
/// operation) adds 14.
/// The program 384 (the arguments of a re-entered call) adds 9.
/// The program 385 (place fields of list elements and `Rc` objects) adds
/// 5.
/// The programs 398 and 399 (handlers around runs of functions) add 75.
/// The programs 391 and 392 (parallel iterators) and the other programs of main
/// at f1713a97 add 223.
/// The program 400 (linear values in callbacks) adds 63.
/// The program 387 (the versions of the time of the operation in a copy of
/// the frames) adds 10.
/// The programs 401 to 407 (old known holes), 440 (parts across a second
/// `resume`) and 441 (two handlers at a call) add 493.
/// The program 386 (the cancel first in the chain of a scope body) adds 32.
/// The program 410 (a reference in a part of a local that a call gives
/// to a `multi` callee) adds 23.
/// The program 388 (the copy of the frame of a callee through an `Rc`
/// handle) adds 16.
/// Program 411 (the handle of a task of a function value, and a call that
/// changes an object and moves its handle) adds 16.
/// Program 420 (parallel iterators with steps that are parameters) and the
/// programs of main at 7ba384f1 bring the count to 7526.
/// The programs 442 and 442b (a closure in a parameter of a function type,
/// and the function parts of a parameter) (main) brought the count to 7619.
/// The program 451 (results with stated places) adds 43.
/// The program 452 (tasks in clauses) adds 49.
/// The program 453 (generic functions with tasks) adds 51.
/// The program 454 (calls that move into other code) adds 81.
/// The program 445 (the parts of a type parameter in a linear parameter)
/// adds some.
/// The programs 455 to 465 (hole hunt, rounds 26 to 30) add 142.
/// The programs 466 and 467 (hole hunt, rounds 31 and 32) add 182.
/// The program 468 (hole hunt, round 35) adds 74.
/// The program 469 (hole hunt, round 38) adds 92.
/// The program 444 (the copies of the frames in more shapes) adds 16.
/// The program 446 (the properties of the parts of a value) adds 47.
/// The program 470 (the places of a callback result) adds 12.
/// The program 493 (the places behind a callback result) adds 16.
/// The programs 483 and 484 (hole hunt, round 42) add 61.
/// The program 485 (hole hunt, round 43) adds 13, and 486 (round 46) adds 10.
/// The program 487 (round 47) adds 11, and 488 (round 48) adds 10.
/// The programs 489 to 492 (rounds 52 to 56) add 72.
/// The programs 494 and 495 (rounds 57 and 59) add 51.
/// The programs 504 and 505 (rounds 82 and 83) add 46, with fewer copies of
/// bodies for calls.
/// The programs 506 to 508 (round 84) add 86.
/// The program 509 (round 85) adds 24.
/// The program 530 (pairs that a function gives on) adds 15.
/// The program 510 (round 86) adds 91.
/// The program 532 (closures of closures in nested handlers) adds 45.
/// The program 533 (made closures that no code runs) adds 34.
/// The program 535 (a join of part versions after a copy of the frames)
/// adds 4.
const BORROWING_BODIES: usize = 10398;

/// The bodies of the corpus with an effects proof, at the last count. The
/// mode `fail` (W0504) moved three clauses of `fail` that resume (program
/// 121) from "proved" to "rejected": the type pass rejects them. The check
/// of the nodes in no mirror (`eff_rest`) moved 12 bodies (programs 81 and
/// 226) to "outside": the checker has an effects error at a node in no
/// mirror, so the mirror was no proof of them. The direct check of W0302,
/// W0502 and W0503 on the facts (`eff_moves`, and `live_across_multi` in
/// `eff_rest`) moved 61 bodies to "rejected" and one body (`resource_temporary`
/// of program 125) to "outside": the checker rejects each of them with one
/// of these codes, and the mirror does not see these codes. So the old count
/// was wrong for them. New programs of the corpus brought in 7 more. The
/// capture of a continuation into a closure value (`Capture` of the effects
/// mirror, plan stage F16) brought in 20 clauses that make a closure with
/// their continuation. Program 269 brought in 7 more. The local form of
/// R-RT-TASK brought in 3 more (`in_sim` of program 198). A frame for the
/// handled body of a local handler whose clauses only resume brought in 3
/// more (`63_suspension` `quiet_clause`, `89_abort_paths`
/// `resumed_consumes`, `270_rerun_clause_copy` `local_inner`). No abort
/// point for a spared value in `eff_refines` brought in 2 more
/// (`124_local_suspends` `inline_multi`, `201_once_spared`
/// `linear_after_multi`). A read of a linear value of a frame in another
/// body (a closure body or a clause body that only reads it) brought in 4
/// more (`71_closure_modes` `reads_only`, `72_linear_drops` `closure_reads`
/// and `clause_reads`, and one body of a function with an error).
/// The split of the facts that the check reads brought in 3 more, and
/// program 271 brought in 8 more (as for `BORROWING_BODIES`).
/// A linear value that moves into a block or a closure that starts a task
/// with no linear capture brought in 3 more (`163_task_starts`
/// `block_then_task`, `closure_then_task` and `clause_then_task`).
/// A `resume` that passes up only what the handled body can do (the
/// `rups` of a clause) brought in `270_rerun_clause_copy` `once_only`, body 1.
/// A move in a clause of a value of the site (the facts give it at the
/// `perform`) brought in `153_partial_linear` `clause_whole`, and program
/// 272 brought in 20 more.
/// A clause that gives a value of the site back at its end brought in 25
/// bodies of program 273, and its cases of clauses that a callee runs zero
/// times or more than once 20 more, and its cases of a callee that
/// performs in a handled body 7 more, and its cases of the order of the
/// operations at a call and of callees that do not return 23 more, and its
/// cases of new values at a run node and of code of a clause after its
/// `resume` 18 more. The end of a value with no move at a node of the
/// normal path (`unwound_at`), an overwrite in another body, a value of a
/// frame around that a handled body only binds, and an edge that acquires
/// a value that is live at the join on another path brought in 4 more, and
/// the cases of program 273 of a clause that gives `t` an empty value or a
/// new value of a value that was `None` or moved 8 more. The abort from
/// `Ret` of a call whose callee fails after the runs, and its cases of
/// program 273, brought in 9 more, and the callees of its case of a
/// perform in a call 5 more. The abort rule that reads `unwound_at`
/// (W0602), and its cases of program 273, brought in 8 more. The later
/// runs at `Main` and the runs of a handler that does not serve each
/// operation of a call, with their cases of program 273, brought in 17
/// more. The count after the programs 274 to 283 is 5509 (program 283 has
/// 29 bodies). The count after the programs 284 to 294 is 5613, and
/// program 295 brings in 40 more: 5653. A `multi` operation of a local
/// handler whose clause can stop an abort copies only the frames of its
/// handled body (the effect `EFF_MIXED` of the mirror,
/// `proofs/effects/src/mixed.rs`): program 297 brings in 26 of its 27
/// bodies (`body_copy`, W0503, is out): 5679. Program 299 brings in 30 more: 5709.
/// Program 308 brings in 14 more: 5723.
/// Program 309 brings in 17 more: 5740.
/// Program 300 brings in 22 more (its bad cases are out): 5762.
/// Program 310 brings in 24 more (its two bad functions are out): 5786.
/// Program 311 and the programs of main since the last count: 5861.
/// The programs 298, 320 and 321 (values through carriers) give the last
/// count.
/// The programs 296, 298, 301 to 307 and 320 (values through carriers, closures
/// and handlers) give the last count.
/// Program 363 (runs of a closure that a closure gives back) brings in 25
/// more: 6459.
/// Program 312 brings in 32 more (its two bad functions are out): 6491.
/// A case of program 305 (a list with one of two closures) brings in 3
/// more: 6494.
/// Programs 364 and 365 add 49, and the mirror glue of the last carried
/// values brings in 4 more: 6547.
/// Program 367 (wide closure values) brings in 19 more: 6566.
/// Program 370 (results through an `Rc` handle) brings in 9 more: 6575.
/// Program 366 adds 17: 6564.
/// Program 369 adds 17: 6581.
/// The merge of programs 366 to 370: 368 brings in 11, 367 and 370
/// bring in 28, and 366 and 369 bring in 34: 6620. The `main` of program
/// 368 no longer runs its bad case: 6619.
/// Program 371 adds 25: 6644.
/// The programs 341 to 345 (callbacks that tasks keep or run) add 83.
/// The programs 346 to 348 (returned closures and callbacks that keep a
/// reference) add 104.
/// The program 349 (places that are gone at a later run) adds 33.
/// The merge of track P with main (programs 341 to 349), the new cases
/// of program 366 (`swapped_element` and three bad cases), and a binding
/// at the last end of a variable of a made closure after a run
/// (`foreign_ref_binds`): 6868.
/// Program 372 adds 32: 6676.
/// The merge of program 372 (track P) with the count above: 6900.
/// The programs 373 and 374 (references of a copied frame) add 47.
/// The merge of programs 373 and 374 (main) with the count above: 6947.
/// The program 375 (a closure that stores a plain function value) adds 17.
/// The merge of program 375 (track P) with the count above: 6964.
/// The program 377 (the bindings of the copy of a frame) adds 12: 6976.
/// The programs 380 and 381 (references into an `Rc` object that code of a
/// caller changes) add 44.
/// The program 383 (the frames that a callee runs) adds 9.
/// The program 382 (a clause moves a part of a value) adds 30.
/// The program 397 (a clause reads a local of an ended frame) adds 31.
/// The program 408 (functions as values that give a local) adds 29.
/// The program 409 (structs with a reference into themselves) adds 29.
/// The program 393 (two places of a function that are one place) adds 61.
/// The program 394 (one value with two references into one place) adds 35.
/// The program 395 (a clause runs a function after its `resume`) adds 50.
/// The programs 390 (slice methods) and 396 (kept callbacks) add 67.
/// The program 376 (a closure that gives a captured reference to an
/// operation) adds 17.
/// The program 384 (the arguments of a re-entered call) adds 10.
/// The program 385 (place fields of list elements and `Rc` objects) adds
/// 7.
/// The programs 398 and 399 (handlers around runs of functions) add 85.
/// The programs 391 and 392 (parallel iterators) and the other programs of main
/// at f1713a97 add 222.
/// The program 400 (linear values in callbacks) adds 41.
/// The program 387 (the versions of the time of the operation in a copy of
/// the frames) adds 11.
/// The programs 401 to 407 (old known holes), 440 (parts across a second
/// `resume`) and 441 (two handlers at a call) add 483.
/// The program 386 (the cancel first in the chain of a scope body) adds 32.
/// The program 410 (a reference in a part of a local that a call gives
/// to a `multi` callee) adds 32.
/// The program 388 (the copy of the frame of a callee through an `Rc`
/// handle) adds 17.
/// A `Task<T>` handle whose `on abort` comes from a type argument, checked
/// with no `on abort` (`proof::strict_abort`), brings in 5 bodies of program
/// 160, and program 411 adds 17.
/// Program 420 (parallel iterators with steps that are parameters) and the
/// programs of main at 7ba384f1 bring the count to 7774.
/// The programs 442 and 442b (a closure in a parameter of a function type,
/// and the function parts of a parameter) (main) brought the count to 7830.
/// The program 451 (results with stated places) adds 52.
/// The program 452 (tasks in clauses) adds 49.
/// The program 453 (generic functions with tasks) adds 51.
/// The program 454 (calls that move into other code) adds 81.
/// The program 445 (the parts of a type parameter in a linear parameter)
/// adds some.
/// The programs 455 to 465 (hole hunt, rounds 26 to 30) add 148.
/// The programs 466 and 467 (hole hunt, rounds 31 and 32) add 186.
/// The program 468 (hole hunt, round 35) adds 84.
/// The program 469 (hole hunt, round 38) adds 101.
/// The program 444 (the copies of the frames in more shapes) adds 18.
/// The program 446 (the properties of the parts of a value) adds 34.
/// The program 470 (the places of a callback result) adds 15.
/// The program 493 (the places behind a callback result) adds 21.
/// The programs 483 and 484 (hole hunt, round 42) add 71.
/// The program 485 (hole hunt, round 43) adds 15, and 486 (round 46) adds 12.
/// The program 487 (round 47) adds 13, and 488 (round 48) adds 11.
/// The programs 489 to 492 (rounds 52 to 56) add 78.
/// The programs 494 and 495 (rounds 57 and 59) add 56.
/// The programs 504 and 505 (rounds 82 and 83) add 46, with fewer copies of
/// bodies for calls.
/// The programs 506 to 508 (round 84) add 55.
/// The program 509 (round 85) adds 21.
/// The program 530 (pairs that a function gives on) adds 17.
/// The program 510 (round 86) adds 92.
/// The program 532 (closures of closures in nested handlers) adds 45.
/// The program 533 (made closures that no code runs) adds 38.
/// The program 535 (a join of part versions after a copy of the frames)
/// adds 5.
const EFFECTS_BODIES: usize = 10701;

/// The bodies that the effects check of the mirror rejects, at the last
/// count. The tokens of the mirror (affine values and `once` values,
/// `docs/plan/core-ir.md` 6) moved 56 bodies from a rejection on the facts
/// only (W0302, W0502 and W0503) to this rejection, and one body from
/// "an effects error at a node in no mirror". The model proves these
/// codes now (`proofs/link/src/affine_link.rs`). The rule of the linear
/// uses and the copy rule with `spec_held` moved the last 5 bodies: three
/// with W0302 or W0502 of a linear value, two with the second and the
/// third rules of W0503. The capture of a continuation (plan stage F16)
/// moved one clause with W0502 here. The bad cases of
/// `270_rerun_clause_copy` (W0503 at a copied `resume`) add one. The bad
/// cases of program 273 of the order of the operations at a call add two
/// (216 is the exact count; the floor was 215 before). The exact count
/// after the programs 274 to 283 is 222, and after the programs 284 to 295
/// it is 233. The bad cases of program 300 add two: 235. The bad cases of
/// program 310 add two: 237. The bad cases of program 312 add two: 239.
/// The exact count with the programs of main up to the carried values
/// glue (`carrier_values`) is 296.
/// Program 368 adds one: 297.
/// The exact count on main before program 411 is 298.
/// The program 445 (the parts of a type parameter in a linear parameter)
/// adds 2: 300.
/// Program 446 (the properties of the parts of a value) brings the count
/// to 351.
/// Program 530 (pairs that a function gives on) brings the count to 354.
const EFFECTS_BY_MODEL: usize = 354;

/// The most bodies that only the facts reject for W0302, W0502 or W0503,
/// at the last count. The model does not prove these rejections. The bodies are
/// `landing_moves` of program 302 and `bad_move` of program 450: a clause moves
/// a value at a node of the handled body, and the site uses it later. In
/// `once_before_abort` of program 455, a callee moves the value and then fails
/// into the clause. The
/// mirror has no token for a value with a fact at a node of a handled body.
const EFFECTS_ON_FACTS: usize = 3;

/// The bodies of the corpus with the two proofs, at the last count.
/// Borrows through an `Rc` handle brought in more. The check of the held
/// references moved one out (as for `BORROWING_BODIES`). The local form of
/// R-RT-TASK brought in 3 more (`in_sim` of program 198). A frame for the
/// handled body of a local handler whose clauses only resume brought in 3
/// more (as for `EFFECTS_BODIES`), no abort point for a spared value 2
/// more. A one-place wildcard step as a wildcard step brought in 9 more,
/// and the call that a `multi` resume runs again one more (as for
/// `BORROWING_BODIES`). The references that a callee frame holds across a
/// `multi` row brought in 5 more, a move of a borrowed `Rc` handle at a
/// call 2 more.
/// The invalidations of a larger change of B1 in the `gen` facts of the
/// mirror brought in 17 more (as for `BORROWING_BODIES`).
/// A new parameter for a value with no reference of the body brought in 5
/// more (as for `BORROWING_BODIES`).
/// A call result into a local that the body starts brought in 4 more (as
/// for `BORROWING_BODIES`).
/// A read of a linear value in another body brought in 4 more (as for
/// `EFFECTS_BODIES`).
/// A load of a caller slot at a node with other references brought in 4
/// more (as for `BORROWING_BODIES`).
/// A store through a dereference that a later node reads brought in one
/// more (as for `BORROWING_BODIES`).
/// The split of the facts that the check reads brought in 3 more, and
/// program 271 brought in 8 more (as for `BORROWING_BODIES`).
/// A copy of a whole local into a closure value brought in one more (as
/// for `BORROWING_BODIES`).
/// A run that gets the closure values that its `Kept` captures read brought
/// in 4 more (as for `BORROWING_BODIES`,
/// A binding at the `FrameEnd` node of a call brought in one more (as for
/// `BORROWING_BODIES`).
/// A `Copy` node that makes a closure value again brought in one more (as
/// for `BORROWING_BODIES`).
/// Makers of one closure family that capture the references of all of them
/// brought in 5 more (as for `BORROWING_BODIES`).
/// A borrow through a copied `Rc` handle at a `Copy` node brought in one
/// more (as for `BORROWING_BODIES`).
/// A linear value that moves into a block that starts a task brought in 3
/// more (as for `EFFECTS_BODIES`).
/// A function item as a closure value brought in one more (as for
/// `BORROWING_BODIES`).
/// A move that takes references behind a `Box` along brought in one more
/// (as for `BORROWING_BODIES`).
/// A variable of a closure body with no use at a run brought in 4 more (as
/// for `BORROWING_BODIES`).
/// An aggregate with more operands that hold references brought in 2 more
/// (as for `BORROWING_BODIES`).
/// A load through a `Box` or an `Rc` handle brought in 3 more (as for
/// `BORROWING_BODIES`).
/// A `resume` that passes up only what the handled body can do brought in
/// one more (as for `EFFECTS_BODIES`).
/// The test of a variant of a `Kept` capture brought in 4 more (as for
/// `BORROWING_BODIES`).
/// A version of a part of a parameter at the entry brought in one more (as
/// for `BORROWING_BODIES`).
/// More handles of B1rc brought in 3 more (as for `BORROWING_BODIES`).
/// A move in a clause of a value of the site brought in one more, and
/// program 272 brought in 20 more (as for `EFFECTS_BODIES`).
/// A closure value of a part that a `Kept` capture reads brought in 3 more
/// (as for `BORROWING_BODIES`).
/// New mutable references to the changed places of an argument brought in
/// one more (as for `BORROWING_BODIES`).
/// Starts of their own for each set of edges into a `Copy` node brought in
/// 2 more (as for `BORROWING_BODIES`).
/// A binding right after a call brought in one more (as for
/// `BORROWING_BODIES`).
/// A late binding of a copy brought in one more (as for
/// `BORROWING_BODIES`).
/// A new make of a closure value before each run brought in 2 more (as for
/// `BORROWING_BODIES`).
/// A version of a closure variable for each list of captures brought in one
/// more (as for `BORROWING_BODIES`).
/// Program 273 brought in 24 more (as for `EFFECTS_BODIES`), and 20 more
/// with its cases of clauses that a callee runs zero times or more than once,
/// and 7 more with its cases of a callee that performs in a handled body,
/// and 23 more with its cases of the order of the operations at a call and
/// of callees that do not return, and 18 more with its cases of new values
/// at a run node and of code of a clause after its `resume`.
/// The end of a value with no move at a node of the normal path and the
/// other changes of the effects mirror brought in 4 more, and the cases of
/// program 273 of a clause that gives `t` an empty value or a new value of
/// a value that was `None` or moved 8 more (as for `EFFECTS_BODIES`). The
/// abort from `Ret` of a call whose callee fails after the runs, and its
/// cases of program 273, brought in 9 more, and the callees of its case of
/// a perform in a call 5 more. The abort rule that reads `unwound_at`
/// (W0602), and its cases of program 273, brought in 8 more. The later
/// runs at `Main` and the runs of a handler that does not serve each
/// operation of a call, with their cases of program 273, brought in 17
/// more. The count after the programs 274 to 283 is 5025 (program 283 has
/// 28 bodies). The count after the programs 284 to 294 is 5118, and
/// program 295 brings in 40 more: 5158. Program 297 brings in 26 more
/// (as for `EFFECTS_BODIES`): 5184. Program 299 brings in 30 more:
/// 5214.
/// Program 308 brings in 14 more: 5228.
/// Program 309 brings in 16 more: 5244.
/// Program 300 brings in 22 more: 5266.
/// Program 310 brings in 24 more: 5290.
/// Program 311 and the programs of main since the last count: 5364.
/// The programs 298, 320 and 321 (values through carriers) give the last
/// count.
/// The programs 296, 298, 301 to 307 and 320 (values through carriers, closures
/// and handlers) give the last count.
/// Program 363 (runs of a closure that a closure gives back) brings in 25
/// more: 5903.
/// Program 312 brings in 32 more: 5935.
/// and handlers) bring the count to 5878. A result after a run of a function
/// value of the arguments (`call_rets`, `183_no_ir_callee` `keeps_a_change`)
/// gives the last count.
/// A case of program 305 (a list with one of two closures) brings in 3
/// more: 5939.
/// More mirror glue (the bindings that a run of another body gives,
/// merged captures, joins of kept values and task results) brings in
/// 6 more: 5945.
/// Programs 364 and 365 (function parameters that run in tasks) add 49.
/// The mirror glue of the last carried values brings in 4 more: 5998.
/// The retries of the enum payloads bring in 2 more: 6000.
/// Program 367 (wide closure values) brings in 17 more: 6017.
/// Program 370 (results through an `Rc` handle) brings in 7 more: 6024.
/// Program 366 (new values of captured references) adds 17: 6017.
/// Program 369 (a captured reference that a closure body rebinds and then
/// reads) adds 16, 8 of them with the write of a `Kept` capture as a
/// binding: 6033.
/// The merge of programs 366 to 370: 368 brings in 11, 367 and 370
/// bring in 24, and 366 and 369 bring in 33: 6068. The `main` of program
/// 368 no longer runs its bad case: 6067.
/// Program 371 adds 21, and its glue brings in 2 more: 6090.
/// The programs 341 to 345 (callbacks that tasks keep or run) add 83.
/// The programs 346 to 348 (returned closures and callbacks that keep a
/// reference) add 95.
/// The program 349 (places that are gone at a later run) adds 29.
/// The merge of track P with main (programs 341 to 349), the new cases
/// of program 366 (`swapped_element` and three bad cases), and a binding
/// at the last end of a variable of a made closure after a run
/// (`foreign_ref_binds`): 6299.
/// Program 372 adds 28: 6118.
/// The merge of program 372 (track P) with the count above: 6327.
/// The programs 373 and 374 (references of a copied frame) add 31.
/// The merge of programs 373 and 374 (main) with the count above: 6358.
/// The program 375 (a closure that stores a plain function value) adds 16.
/// The merge of program 375 (track P) with the count above: 6374.
/// The program 377 (the bindings of the copy of a frame) adds 11: 6385.
/// The programs 380 and 381 (references into an `Rc` object that code of a
/// caller changes) add 42.
/// The program 383 (the frames that a callee runs) adds 8.
/// The program 382 (a clause moves a part of a value) adds 30.
/// The program 397 (a clause reads a local of an ended frame) adds 26.
/// The program 408 (functions as values that give a local) adds 22.
/// The program 409 (structs with a reference into themselves) adds 18.
/// The program 393 (two places of a function that are one place) adds 61.
/// The program 394 (one value with two references into one place) adds 33.
/// The program 395 (a clause runs a function after its `resume`) adds 40.
/// The programs 390 (slice methods) and 396 (kept callbacks) add 55.
/// The program 376 (a closure that gives a captured reference to an
/// operation) adds 14.
/// The program 384 (the arguments of a re-entered call) adds 9.
/// The program 385 (place fields of list elements and `Rc` objects) adds
/// 5.
/// The programs 398 and 399 (handlers around runs of functions) add 75.
/// The programs 391 and 392 (parallel iterators) and the other programs of main
/// at f1713a97 add 222.
/// The program 400 (linear values in callbacks) adds 41.
/// The program 387 (the versions of the time of the operation in a copy of
/// the frames) adds 10.
/// The programs 401 to 407 (old known holes), 440 (parts across a second
/// `resume`) and 441 (two handlers at a call) add 443.
/// The program 386 (the cancel first in the chain of a scope body) adds 32.
/// The program 410 (a reference in a part of a local that a call gives
/// to a `multi` callee) adds 23.
/// The program 388 (the copy of the frame of a callee through an `Rc`
/// handle) adds 16.
/// The 5 bodies of program 160 with an effects proof now
/// (`proof::strict_abort`) and program 411 (16) bring in 21.
/// Program 420 (parallel iterators with steps that are parameters) and the
/// programs of main at 7ba384f1 bring the count to 7114.
/// The programs 442 and 442b (a closure in a parameter of a function type,
/// and the function parts of a parameter) (main) brought the count to 7170.
/// The program 451 (results with stated places) adds 43.
/// The program 452 (tasks in clauses) adds 49.
/// The program 453 (generic functions with tasks) adds 51.
/// The program 454 (calls that move into other code) adds 77.
/// The program 445 (the parts of a type parameter in a linear parameter)
/// adds some.
/// The programs 455 to 465 (hole hunt, rounds 26 to 30) add 138.
/// The programs 466 and 467 (hole hunt, rounds 31 and 32) add 182.
/// The program 468 (hole hunt, round 35) adds 74.
/// The program 469 (hole hunt, round 38) adds 92.
/// The program 444 (the copies of the frames in more shapes) adds 16.
/// The program 446 (the properties of the parts of a value) adds 34.
/// The program 470 (the places of a callback result) adds 12.
/// The program 493 (the places behind a callback result) adds 16.
/// The programs 483 and 484 (hole hunt, round 42) add 61.
/// The program 485 (hole hunt, round 43) adds 13, and 486 (round 46) adds 10.
/// The program 487 (round 47) adds 11, and 488 (round 48) adds 10.
/// The programs 489 to 492 (rounds 52 to 56) add 72.
/// The programs 494 and 495 (rounds 57 and 59) add 51.
/// The programs 504 and 505 (rounds 82 and 83) add 46, with fewer copies of
/// bodies for calls.
/// The programs 506 to 508 (round 84) add 55.
/// The program 509 (round 85) adds 21.
/// The program 530 (pairs that a function gives on) adds 15.
/// The program 510 (round 86) adds 91.
/// The program 532 (closures of closures in nested handlers) adds 45.
/// The program 533 (made closures that no code runs) adds 34.
/// The program 535 (a join of part versions after a copy of the frames)
/// adds 4.
const PROVED_BODIES: usize = 9801;

/// The functions of the corpus with the two proofs of each body, at the
/// last count (one less with `ir_held::held_ok`, one more with the local
/// form of R-RT-TASK, three more with the frames of the local handlers
/// whose clauses only resume, two more with no abort point for a spared
/// value, six more with a one-place wildcard step as a wildcard step, one
/// more with the call that a `multi` resume runs again, five more with the
/// references that a callee frame holds across a `multi` row, two more with
/// a move of a borrowed `Rc` handle at a call, 17 more with the
/// invalidations of a larger change of B1 in the mirror,
/// five more with a new parameter for a value with no reference of the
/// body,
/// four more with a call result into a local that the body starts,
/// three more with a read of a linear value in another body,
/// four more with a load of a caller slot at a node with other
/// references,
/// one more with a store through a dereference that a later node reads,
/// one more with the split of the facts that the check reads, and four
/// more of program 271,
/// one more with a copy of a whole local into a closure value,
/// four more with a run that gets the closure values that its `Kept`
/// captures read,
/// one more with a binding at the `FrameEnd` node of a call,
/// one more with a `Copy` node that makes a closure value again,
/// four more with makers of one closure family that capture the references
/// of all of them,
/// one more with a borrow through a copied `Rc` handle at a `Copy` node,
/// three more with a linear value that moves into a block that starts a
/// task,
/// one more with a function item as a closure value with no captures,
/// one more with a move that takes references behind a `Box` along,
/// four more with a variable of a closure body with no use at a run,
/// two more with an aggregate with more operands that hold references,
/// three more with a load through a `Box` or an `Rc` handle,
/// one more with a `resume` that passes up only what the handled body can
/// do,
/// three more with the test of a variant of a `Kept` capture,
/// one more with a version of a part of a parameter at the entry,
/// three more with more handles of B1rc,
/// one more with a move in a clause of a value of the site, nine of
/// program 272,
/// three more with a closure value of a part that a `Kept` capture reads,
/// one more with new mutable references to the changed places of an
/// argument,
/// one more with starts of their own for each set of edges into a `Copy`
/// node,
/// one more with a binding right after a call,
/// one more with a late binding of a copy,
/// two more with a new make of a closure value before each run,
/// one more with a version of a closure variable for each list of
/// captures,
/// and twelve of program 273, and eight more of its cases of clauses that
/// a callee runs zero times or more than once, and three more of its cases
/// of a callee that performs in a handled body, and ten more of its cases
/// of the order of the operations at a call and of callees that do not
/// return, and four more of its cases of new values at a run node and of
/// code of a clause after its `resume`, and four more of its cases of a
/// clause that gives `t` an empty value or a new value of a value that was
/// `None` or moved), and two more of the clean cases of program 273 of an
/// abort from `Ret` of a call whose callee fails after the runs, and the
/// two callees of its case of a perform in a call, and the two clean cases
/// of program 273 of the abort rule that reads `unwound_at` (W0602), and
/// the clean cases and callees of program 273 of the later runs at `Main`
/// (five more). The count after the programs 274 to 283 is 2490 (program
/// 283 has 16 functions). The count after the programs 284 to 294 is
/// 2553, and program 295 brings in 14 more: 2567. Program 297 brings in 14
/// more (all but `body_copy`): 2581. Program 299 brings in 10 more: 2591.
/// Program 308 brings in 9 more: 2600.
/// Program 309 brings in 9 more: 2609.
/// Program 300 brings in 7 more (all but its 4 bad functions): 2616.
/// Program 310 brings in 11 more: 2627.
/// Program 311 and the programs of main since the last count: 2679.
/// The programs 298, 320 and 321 (values through carriers) give the last
/// count.
/// The programs 296, 298, 301 to 307 and 320 (values through carriers, closures
/// and handlers) give the last count.
/// Program 363 (runs of a closure that a closure gives back) brings in 6
/// more: 2888.
/// Program 312 brings in 13 more: 2901.
/// and handlers) bring the count to 2882. A result after a run of a function
/// value of the arguments (`call_rets`, `183_no_ir_callee` `keeps_a_change`)
/// gives the last count.
/// A case of program 305 (a list with one of two closures) brings in 1
/// more: 2903.
/// More mirror glue (the bindings that a run of another body gives,
/// merged captures, joins of kept values and task results) brings in
/// 1 more: 2904.
/// Programs 364 and 365 (function parameters that run in tasks) add 18.
/// The mirror glue of the last carried values brings in 1 more: 2923.
/// The retries of the enum payloads bring in 2 more: 2925.
/// Program 367 (wide closure values) brings in 6 more: 2931.
/// Program 370 (results through an `Rc` handle) brings in 7 more: 2938.
/// Program 366 (new values of captured references) adds 11: 2936.
/// Program 369 (a captured reference that a closure body rebinds and then
/// reads) adds 9, 6 of them with the write of a `Kept` capture as a
/// binding: 2945.
/// The merge of programs 366 to 370: 368 brings in 5, 367 and 370 bring
/// in 13, and 366 and 369 bring in 20: 2963.
/// Program 371 adds 12, and its glue brings in 2 more: 2977.
/// The programs 341 to 345 (callbacks that tasks keep or run) add 35.
/// The programs 346 to 348 (returned closures and callbacks that keep a
/// reference) add 42.
/// The program 349 (places that are gone at a later run) adds 13.
/// The merge of track P with main (programs 341 to 349), the new cases
/// of program 366 (`swapped_element` and three bad cases), and a binding
/// at the last end of a variable of a made closure after a run
/// (`foreign_ref_binds`): 3068.
/// Program 372 adds 8: 2985.
/// The merge of program 372 (track P) with the count above: 3076.
/// The programs 373 and 374 (references of a copied frame) add 11.
/// The merge of programs 373 and 374 (main) with the count above: 3087.
/// The program 375 (a closure that stores a plain function value) adds 7.
/// The merge of program 375 (track P) with the count above: 3094.
/// The program 377 (the bindings of the copy of a frame) adds 6: 3100.
/// The programs 380 and 381 (references into an `Rc` object that code of a
/// caller changes) add 25.
/// The program 383 (the frames that a callee runs) adds 6.
/// The program 382 (a clause moves a part of a value) adds 19.
/// The program 397 (a clause reads a local of an ended frame) adds 5.
/// The program 408 (functions as values that give a local) adds 9.
/// The program 409 (structs with a reference into themselves) adds 15.
/// The program 393 (two places of a function that are one place) adds 35.
/// The program 394 (one value with two references into one place) adds 26.
/// The program 395 (a clause runs a function after its `resume`) adds 8.
/// The programs 390 (slice methods) and 396 (kept callbacks) add 21.
/// The program 376 (a closure that gives a captured reference to an
/// operation) adds 4.
/// The program 384 (the arguments of a re-entered call) adds 6.
/// The program 385 (place fields of list elements and `Rc` objects) adds
/// 5.
/// The programs 398 and 399 (handlers around runs of functions) add 22.
/// The programs 391 and 392 (parallel iterators) and the other programs of main
/// at f1713a97 add 35.
/// The program 400 (linear values in callbacks) adds 24.
/// The program 387 (the versions of the time of the operation in a copy of
/// the frames) adds 6.
/// The programs 401 to 407 (old known holes), 440 (parts across a second
/// `resume`) and 441 (two handlers at a call) add 224.
/// The program 386 (the cancel first in the chain of a scope body) adds 12.
/// The program 410 (a reference in a part of a local that a call gives
/// to a `multi` callee) adds 8.
/// The program 388 (the copy of the frame of a callee through an `Rc`
/// handle) adds 8.
/// The 5 functions of program 160 and program 411 (15) bring in 20.
/// Program 420 (parallel iterators with steps that are parameters) and the
/// programs of main at 7ba384f1 bring the count to 3386.
/// The programs 442 and 442b (a closure in a parameter of a function type,
/// and the function parts of a parameter) (main) brought the count to 3412.
/// The program 451 (results with stated places) adds 11.
/// The program 452 (tasks in clauses) adds 23.
/// The program 453 (generic functions with tasks) adds 22.
/// The program 454 (calls that move into other code) adds 29.
/// The program 445 (the parts of a type parameter in a linear parameter)
/// adds some.
/// The programs 455 to 465 (hole hunt, rounds 26 to 30) add 57.
/// The programs 466 and 467 (hole hunt, rounds 31 and 32) add 77.
/// The program 468 (hole hunt, round 35) adds 35.
/// The program 469 (hole hunt, round 38) adds 47.
/// The program 444 (the copies of the frames in more shapes) adds 8.
/// The program 446 (the properties of the parts of a value) adds 29.
/// The program 470 (the places of a callback result) adds 8.
/// The program 493 (the places behind a callback result) adds 8.
/// The programs 483 and 484 (hole hunt, round 42) add 11.
/// The program 485 (hole hunt, round 43) adds 4, and 486 (round 46) adds 3.
/// The program 487 (round 47) adds 3, and 488 (round 48) adds 2.
/// The programs 489 to 492 (rounds 52 to 56) add 18.
/// The programs 494 and 495 (rounds 57 and 59) add 16.
/// The programs 504 and 505 (rounds 82 and 83) add 22, with fewer copies of
/// bodies for calls.
/// The programs 506 to 508 (round 84) add 37.
/// The program 509 (round 85) adds 11.
/// The program 530 (pairs that a function gives on) adds 15.
/// The program 510 (round 86) adds 14.
/// The program 532 (closures of closures in nested handlers) adds 13.
/// The program 533 (made closures that no code runs) adds 7.
/// The program 535 (a join of part versions after a copy of the frames)
/// adds 2.
const PROVED_FUNCTIONS: usize = 4504;

/// The most bodies of the soundness gap, at the last count: bodies with no
/// proof whose function has no error of the checker
/// (`GapClass::is_gap`). A body whose own function has an error (for
/// example W0313 or W0314: a task or a fork branch that resumes a
/// continuation of this task stays a static error) is correctly refused,
/// not a gap. The check of the held references (`ir_held::held_ok`) adds
/// one body (`element_ref_ok` of program 179). The errors of the rules of
/// Z1 in a program that the check rejects for another error moved 12 bodies
/// to correctly refused (W0314 of `122_cont_escape` and `84_task_stores`).
/// Fine labels moved 8 bodies out of the gap (`01_places` `tick` and
/// `03_modes` `heal_all` among them). The W0708 of one function in a
/// rejected program (`driver::hidden_refusals`: a function whose facts are
/// not full, where an error of another function hid the refusal) moved 25
/// bodies to correctly refused. The W0503 of a `resume` whose run a later
/// run of a waiting clause copies (`copied_resumes`) moved `63_suspension`
/// `at_resume_clause` body 1 to correctly refused; program 270 adds two
/// clean clause bodies that the effects mirror keeps out (`once_only` and
/// `local_inner`), so the count is one more. A frame for the handled body
/// of a local handler whose clauses only resume moved 3 bodies out of the
/// gap (`quiet_clause`, `resumed_consumes`, `local_inner`). No abort point
/// for a spared value in `eff_refines` moved 2 more (`inline_multi`,
/// `linear_after_multi`). A one-place wildcard step as a wildcard step
/// moved 6 bodies out of the gap (`102_wild_instances` `hit` and
/// `split_fields`, `103_wild_lend` `lend_wild_base`, `35_wild_places`
/// `other_field`, `76_ref_flow` `use_find_ok`). A new `CallRet` before the
/// `Ret` node of a call that a `multi` resume runs again moved
/// `102_wild_instances` `bump` out. The references that a callee frame
/// holds across a `multi` row (`frame_binds`) moved 5 more out
/// (`199_rc_across_row` `read_between`, `cleared_after_last` and
/// `other_field_between`, `166_rebind_then_change`
/// `rebind_then_change_another`, `47_arg_escape` `keeps_other`). A move of
/// an `Rc` handle that the body borrows through, at a call with a mutable
/// argument that is a reference to the handle itself, moved 2 more out
/// (`199_rc_across_row` `own_handle` and `own_handle_cleared`).
/// The invalidations of a larger change of B1 in the `gen` facts of the
/// mirror (`coarse_gens`) moved 11 bodies out of the gap
/// (`102_wild_instances` `count`, `87_stored_refs` `grow` and
/// `grow_inferred`, `197_fn_values_across_ops` `clear_picked`, and more
/// of programs 111, 116, 184 and 222).
/// A new parameter for a value with no reference of the body moved 4 more
/// out (`102_wild_instances` `find`, `143_arg_roots` `hof_runs_stored`,
/// `177_o3_5_field_closure_tasks` `ok_vec_field`,
/// `230_fn_values_in_results` `ap2`).
/// A call result into a local that the body starts (`descend`) moved 3
/// more out (`165_store_through_held_ref` `main`, `173_maker_results`
/// `reads_only` and `reference_after_the_run`).
/// A read of a linear value of a frame in another body moved 3 more out
/// (`71_closure_modes` `reads_only`, `72_linear_drops` `closure_reads` and
/// `clause_reads`).
/// A load of a caller slot at a node with other references moved 4 more
/// out (`179_r3rt2_match_through_ref` `clear_then`,
/// `180_r3rt3_held_refs_at_call` `read_field`, `186_recursive_list_loop`
/// `first`, `87_stored_refs` `grow_opt`).
/// A store through a dereference that a later node reads moved
/// `154_unset_nested` `new_box_set` out.
/// The split of the facts that the check reads (`driver::merged`) moved 3
/// more out (`63_suspension` `fresh_in_closure_after`: the check read `ir`
/// facts that are not full, and the proof read the copy facts).
/// A copy of a whole local into a closure value moved
/// `113_returned_closures` `wrap_of` out.
/// A run of a closure value that gets the closure values that its `Kept`
/// captures read moved 3 more out (`220_nested_known_refs` `ref_across_ok`,
/// `push_in_scope_ok` and `timeout_item_slot_ok`).
/// A binding at the `FrameEnd` node of a call that stores into the referent
/// of a parameter moved `165_store_through_held_ref` `param_no_change` out.
/// A `Copy` node that makes a closure value of the frame again moved
/// `189_indirect_pass_on` `caller_multi_pass_on_ok` out.
/// Makers of one closure family that capture the references of all of them
/// moved 3 more out (`100_loop_chains` `fn_chain_clean` and
/// `task_chain_clean`, `111_late_capture` `late_fn_before`).
/// A borrow through a copied `Rc` handle at a `Copy` node moved
/// `199_rc_across_row` `own` out.
/// A linear value that moves into a block or a closure that starts a task
/// with no linear capture moved the 3 bodies of `163_task_starts` out.
/// A function item as a closure value with no captures moved
/// `113_returned_closures` `field_of` out.
/// A move that takes references behind a `Box` along moved
/// `154_unset_nested` `move_set` out.
/// A variable of a closure body with no use at a run moved body 1 of
/// `116_rc_stores` `closure_param_group` and of `117_late_nested`
/// `part_after` out.
/// An aggregate with more operands that hold references as a choice of
/// copies moved `107_held_refs` `tuple_scalar` and `186_recursive_list_loop`
/// `refs_before` out.
/// A load through a `Box` or an `Rc` handle as a copy of the variable of
/// the owner moved body 2 of `177_o3_5_field_closure_tasks`
/// `ok_boxed_struct` and `176_unknown_runs` `made_in_rc` out.
/// A `resume` that passes up only what the handled body can do (the `rups`
/// of a clause) moved `270_rerun_clause_copy` `once_only`, body 1, out.
/// The test of a variant of a `Kept` capture as a borrow of the place of
/// the maker moved body 2 of `177_o3_5_field_closure_tasks` `ok_opt_field`
/// and body 1 of `130_task_locals` `task_reads_kept` out.
/// A version of a part of a parameter at the entry as a parameter moved
/// `73_immovable` `param_frame_set` out.
/// More handles of B1rc (a handle in a field, a handle local with no
/// handle place, the outer handle of `Rc<Rc<T>>`) moved `33_rc_deps`
/// `group_ret_s` and `receiver_field` and `184_rc_handle_copy` `main` out.
/// A move in a clause of a value of the site moved `153_partial_linear`
/// `clause_whole` out.
/// A closure value of a part that a `Kept` capture reads moved
/// `177_o3_5_field_closure_tasks` `ok_field_assigned` out.
/// New mutable references to the changed places of an argument moved
/// `165_store_through_held_ref` `no_change` out.
/// A violation in the report of the checker on the facts of a function is
/// an error of the function (`proof::fn_has_error`): `231_resumed_fn_values`
/// `main`, whose facts hold the bad copies of its callees, is correctly
/// refused.
/// Starts of their own for each set of edges into a `Copy` node moved
/// `221_kont_rows` `rest_ok` out.
/// A binding right after a call that changes the root of a load moved
/// `179_r3rt2_match_through_ref` `element_ref_ok` out.
/// A late binding of a copy whose groups have roots that start after it
/// moved `117_late_nested` `main` out.
/// A new make of a closure value before each run moved `111_late_capture`
/// `late_ref_valid` and `117_late_nested` `nested_valid` out.
/// A version of a closure variable for each list of captures of its makers
/// moved `132_scope_escape` `replaced`, the last body, out.
const GAP_BODIES: usize = 0;

#[test]
fn the_corpus_proof_coverage_does_not_drop_and_has_no_disagreement() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut paths: Vec<_> = fs::read_dir(root.join("tests/programs"))
        .expect("tests/programs exists")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "wf"))
        .collect();
    paths.sort();
    let (mut pb, mut ab, mut pf, mut af) = (0usize, 0usize, 0usize, 0usize);
    let (mut borrowing, mut effects) = (0usize, 0usize);
    let mut reasons: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    let mut disagreements = Vec::new();
    let mut classes = [0usize; 4];
    for path in paths {
        let src = fs::read_to_string(&path).expect("the program is readable");
        let name = path
            .file_name()
            .map_or_else(String::new, |n| n.to_string_lossy().into_owned());
        let c = check_source(&name, &src, Options::from_markers(&src));
        let cov = coverage(&c);
        for (n, m) in classes.iter_mut().zip(cov.class_counts(&c)) {
            *n += m;
        }
        let (p, a) = cov.bodies();
        pb += p;
        ab += a;
        borrowing += cov.bodies_by(Cert::Borrowing).0;
        effects += cov.bodies_by(Cert::Effects).0;
        let (p, a) = cov.functions();
        pf += p;
        af += a;
        for (r, n) in cov.reasons() {
            *reasons.entry(r).or_default() += n;
        }
        for (f, k, cert, why) in cov.disagreements() {
            disagreements.push(format!("{name}: `{f}` body {k} ({}): {why}", cert.name()));
        }
    }
    eprintln!("proof coverage: {pb} of {ab} bodies proved ({pf} of {af} functions)");
    eprintln!("  borrowing: {borrowing} of {ab} bodies, effects: {effects} of {ab} bodies");
    for (class, n) in GapClass::ALL.iter().zip(classes) {
        eprintln!("  class {}: {n} bodies", class.name());
    }
    let gap: usize = GapClass::ALL
        .iter()
        .zip(classes)
        .filter(|(g, _)| g.is_gap())
        .map(|(_, n)| n)
        .sum();
    eprintln!("  soundness gap: {gap} bodies");
    let mut top: Vec<_> = reasons.into_iter().collect();
    top.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    for (r, n) in &top {
        eprintln!("  {n:5} {r}");
    }
    let count = |key: &str| top.iter().find(|(r, _)| r == key).map_or(0, |(_, n)| *n);
    let by_model = count("effects rejected: the effects check fails: a rule of a node");
    let on_facts = count(
        "effects rejected: the facts have a use after move or a value live across `multi` at a node of the body",
    );
    assert!(
        by_model >= EFFECTS_BY_MODEL,
        "the bodies that the model rejects drop: {by_model}, at least {EFFECTS_BY_MODEL}"
    );
    assert!(
        on_facts == EFFECTS_ON_FACTS,
        "the bodies that only the facts reject grow: {on_facts}, at most {EFFECTS_ON_FACTS}"
    );
    assert!(
        disagreements.is_empty(),
        "the checker accepts a body but a proof rejects it:\n{}",
        disagreements.join("\n")
    );
    assert!(
        borrowing >= BORROWING_BODIES,
        "the bodies with a borrowing proof drop: {borrowing}, at least {BORROWING_BODIES}"
    );
    assert!(
        effects >= EFFECTS_BODIES,
        "the bodies with an effects proof drop: {effects}, at least {EFFECTS_BODIES}"
    );
    assert!(
        pb >= PROVED_BODIES,
        "the proved bodies drop: {pb}, at least {PROVED_BODIES}"
    );
    // The gap is empty: each body of the corpus whose function has no error
    // has a proof. (`<=` with a floor of 0 is `==`.)
    assert_eq!(
        gap, GAP_BODIES,
        "the soundness gap grows: {gap}, at most {GAP_BODIES}"
    );
    assert!(
        pf >= PROVED_FUNCTIONS,
        "the proved functions drop: {pf}, at least {PROVED_FUNCTIONS}"
    );
}

/// A task or a fork branch that resumes a continuation of this task is a
/// static error (W0314, rule A of plan stage R0z). Its bodies have no proof
/// (their facts are not full), but they are correctly refused, not a gap:
/// the error is in their own function. `main` calls them, so its facts are
/// not full: the program is rejected, so the driver reports that refusal in
/// `main` (W0708 of one function, `driver::hidden_refusals`). `in_sim` has
/// full facts: no task lives while its `sim.run` block runs (the local form
/// of R-RT-TASK, track P stage F16b), so each of its bodies is proved.
#[test]
fn a_task_resume_is_correctly_refused_not_a_gap() {
    let src = corpus_program("198_task_resumes.wf");
    let c = check_source("198_task_resumes.wf", &src, Options::from_markers(&src));
    assert!(!c.ok(), "{:?}", c.diags);
    let cov = coverage(&c);
    let classes = cov.classes(&c);
    let class_of = |name: &str| -> Vec<GapClass> {
        classes
            .iter()
            .filter(|(j, _, _)| cov.functions[*j].name == name)
            .map(|&(_, _, g)| g)
            .collect()
    };
    for name in ["in_task", "in_fork"] {
        let got = class_of(name);
        assert!(!got.is_empty(), "{name} has no bodies");
        assert!(
            got.iter().all(|&g| g == GapClass::Refused),
            "{name}: {got:?}"
        );
    }
    let sim = class_of("in_sim");
    assert!(
        !sim.is_empty() && sim.iter().all(|&g| g == GapClass::Proved),
        "in_sim: {sim:?}"
    );
    let main = class_of("main");
    assert!(
        !main.is_empty() && main.iter().all(|&g| g == GapClass::Refused),
        "main: {main:?}"
    );
    assert!(
        c.diags
            .iter()
            .any(|d| d.code == weft_syntax::diag::Code::W0708
                && d.message.starts_with(weft_check::driver::FN_REFUSED)),
        "{:?}",
        c.diags
    );
    assert!(
        !c.refused(),
        "a W0708 of one function is no refusal of the program"
    );
    // In a program with no error, no body is refused.
    let clean = "fn plain() { let v = Vec.new()\n v.push(1)\n print(v.len()) }\n\
        fn main() { plain() }\n";
    let c = check_source("t.wf", clean, Options::from_markers(clean));
    assert!(c.ok(), "{:?}", c.diags);
    let cov = coverage(&c);
    assert!(
        cov.classes(&c)
            .iter()
            .all(|&(_, _, g)| g == GapClass::Proved || g == GapClass::ProgramClean),
        "{:?}",
        cov.classes(&c)
    );
}

/// The facts of `main` of `231_resumed_fn_values` hold a copy of the
/// callees `outer_bad` and `outer_direct_bad` (plan stage R0k-a). A clause
/// of `main` gives them a function value that clears `v` while `r` points
/// into it. So the report of `main` has W0301 errors, and the run of `main`
/// reads a freed cell. The diagnostics point into the callees, but the
/// error is in the facts of `main`: its body is correctly refused, not a
/// gap. `quiet_ok` and `outside_ok` have no error, and their proofs hold.
#[test]
fn an_error_in_the_copy_of_a_callee_refuses_the_caller() {
    let src = corpus_program("231_resumed_fn_values.wf");
    let c = check_source(
        "231_resumed_fn_values.wf",
        &src,
        Options::from_markers(&src),
    );
    assert!(!c.ok(), "{:?}", c.diags);
    let cov = coverage(&c);
    let classes = cov.classes(&c);
    let class_of = |name: &str| -> Vec<GapClass> {
        classes
            .iter()
            .filter(|(j, _, _)| cov.functions[*j].name == name)
            .map(|&(_, _, g)| g)
            .collect()
    };
    let main = class_of("main");
    assert!(
        main.first() == Some(&GapClass::Refused) && main.iter().all(|g| !g.is_gap()),
        "main: {main:?}"
    );
    for name in ["quiet_ok", "outside_ok"] {
        let got = class_of(name);
        assert!(
            !got.is_empty() && got.iter().all(|&g| g == GapClass::Proved),
            "{name}: {got:?}"
        );
    }
}

/// The proof of the function `name` of the coverage of `src`.
fn fn_proof(src: &str, name: &str) -> weft_check::proof::FnProof {
    let c = check_source("t.wf", src, Options::from_markers(src));
    coverage(&c)
        .functions
        .into_iter()
        .find(|f| f.name == name)
        .unwrap_or_else(|| panic!("no function `{name}`"))
}

/// The copies of the frames and the versions of a part get their values in
/// more shapes (program 444): a callee frame below a parameter
/// (`embed::base_chain`), a part of a loop (`Retry::idle_frames`), a clause
/// that no perform runs, a write of a part with no later read
/// (`Retry::unread`), and two borrows of one wildcard group of an `Rc`
/// object (`embed::only_gen_errors`). Each body of the clean functions gets
/// the proofs.
#[test]
fn the_copied_frame_bindings_are_proved() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../tests/programs/444_copied_frame_bindings.wf"
    );
    let src = std::fs::read_to_string(path).expect("program 444");
    for f in [
        "below_a_parameter",
        "part_of_a_loop",
        "clause_with_no_run",
        "part_with_no_read",
        "two_changes_of_an_object",
    ] {
        let p = fn_proof(&src, f);
        assert!(p.proved(), "`{f}` has no proof: {:?}", p.first_unproved());
    }
}

/// Two makers capture the same versions of a part (program 388). Each maker
/// gets a join variable of its own, and the kind of each closure value is
/// the list of its own maker (`embed::part_joins`, `spec_kinds_ok`). Each
/// body of the two functions gets the proofs.
#[test]
fn two_makers_of_one_join_each_get_their_own_kind() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../tests/programs/388_copied_callee_frames.wf"
    );
    let src = std::fs::read_to_string(path).expect("program 388");
    for f in ["closure_of_two_versions", "two_closures_of_two_versions"] {
        let p = fn_proof(&src, f);
        assert!(p.proved(), "`{f}` has no proof: {:?}", p.first_unproved());
    }
}

/// A program with a construct that the facts do not model (here a `resume`
/// of a captured continuation in a fork) keeps out only the component of
/// that construct and the components that reach it. The other components
/// have their facts, and their bodies get the proofs.
#[test]
fn a_construct_with_no_full_facts_keeps_out_only_the_bodies_that_reach_it() {
    let src = "effect Ask { fn ask() -> u64 }\n\
        fn in_fork() / par {\n\
        let r = handle Ask {\n\
        fn ask() {\n\
        let (a, b) = fork(|| resume(1), || 2)   //~ W0314\n\
        a + b\n\
        }\n\
        } in {\n\
        ask() + 1\n\
        }\n\
        print(r)\n\
        }\n\
        fn plain() { let v = Vec.new()\n v.push(1)\n print(v.len()) }\n\
        fn main() / par { in_fork()\n plain() }\n";
    let plain = fn_proof(src, "plain");
    assert!(
        plain.proved(),
        "`plain` has no proof: {:?}",
        plain.first_unproved()
    );
    for f in ["in_fork", "main"] {
        let p = fn_proof(src, f);
        let (_, _, why) = p.first_unproved().expect("an unproved body");
        assert!(
            why.reason()
                .contains(weft_sema::analysis::clause::KONT_CAPTURED),
            "`{f}`: {}",
            why.reason()
        );
        assert!(
            !why.reason().contains("the IR has no components"),
            "`{f}`: {}",
            why.reason()
        );
    }
}

/// A program with a `resume` of a captured continuation that the copies of
/// stage R0k-c1 cover and one that they do not cover (here it escapes its
/// clause, W0313, and the clause calls code after the make, so rule R-LATE
/// does not apply). The check reads the facts of the copies
/// (`Pending::copy_part`), so the function whose `resume` the copies cover
/// has full facts and gets the proofs. The other function stays out.
#[test]
fn a_covered_captured_resume_gets_the_proofs_next_to_an_error() {
    let src = "effect Ask { fn ask() -> u64 }\n\
        effect Note { fn note(x: u64) }\n\
        fn call_it(f: fn()) { f() }\n\
        fn in_place() -> u64 {\n\
        handle Ask { fn ask() { let k = || resume(5)\n k() } } in ask() + 1\n\
        }\n\
        fn to_outer_local() {\n\
        let k = || print(0)\n\
        handle Note { fn note(x) { k = || resume(())\n call_it(|| print(1)) } } in note(1)   //~ W0313\n\
        k()\n\
        }\n\
        fn main() { print(in_place())\n to_outer_local() }\n";
    let p = fn_proof(src, "in_place");
    assert!(
        p.proved(),
        "`in_place` has no proof: {:?}",
        p.first_unproved()
    );
    let p = fn_proof(src, "to_outer_local");
    let (_, _, why) = p.first_unproved().expect("an unproved body");
    assert!(
        why.reason()
            .contains(weft_sema::analysis::clause::KONT_CAPTURED),
        "`to_outer_local`: {}",
        why.reason()
    );
}

/// Rule R-LATE (`weft_sema::factgen::late`): a clause makes a closure that
/// resumes its continuation, and no code runs in the clause after the make.
/// The closure runs only after the clause ends, so its `resume` fails at run
/// time, and the weak facts are full. The component gets the proofs. The
/// clause gives its continuation to the closure value: the effects mirror
/// has a `Capture` at the make (plan stage F16), so the clause gets the
/// effects proof too. In the twin the clause calls code after the make,
/// which could run the closure while the clause runs, so the component
/// stays out.
#[test]
fn a_resume_after_the_end_of_its_clause_gets_the_proofs() {
    let src = "effect Note { fn note(x: u64) }\n\
        fn call_it(f: fn()) { f() }\n\
        fn late() {\n\
        let k = || print(0)\n\
        handle Note { fn note(x) { k = || resume(()) } } in note(1)   //~ W0313\n\
        k()\n\
        }\n\
        fn not_late() {\n\
        let k = || print(0)\n\
        handle Note { fn note(x) { k = || resume(())\n call_it(|| print(1)) } } in note(1)   //~ W0313\n\
        k()\n\
        }\n\
        fn main() { late()\n not_late() }\n";
    let p = fn_proof(src, "late");
    assert_eq!(p.proved_by(Cert::Borrowing), p.bodies.len(), "{p:?}");
    assert!(p.proved(), "`late`: {p:?}");
    let p = fn_proof(src, "not_late");
    let (_, _, why) = p.first_unproved().expect("an unproved body");
    assert!(
        why.reason()
            .contains(weft_sema::analysis::clause::KONT_CAPTURED),
        "`not_late`: {}",
        why.reason()
    );
}

/// A clause that gives its continuation to the block of `sim.run` (a
/// runtime resume node of plan stage R0z Z4b). The make of the block uses
/// the continuation; the effects mirror has a `Capture` there (plan stage
/// F16), so the clause gets the effects proof. Before, it was outside: "a
/// continuation that is not resumed by its clause".
#[test]
fn a_clause_that_captures_its_continuation_gets_the_effects_proof() {
    let src = "effect Ask { fn ask() -> u64 }\n\
        fn in_sim() / clock {\n\
        let r = handle Ask {\n\
        fn ask() {\n\
        sim.run(seed: 1) { let v = resume(1); print(\"in sim {v}\") }\n\
        0\n\
        }\n\
        } in {\n\
        let a = ask()\n\
        a + 1\n\
        }\n\
        print(r)\n\
        }\n\
        fn main() / clock { in_sim() }\n";
    let p = fn_proof(src, "in_sim");
    assert!(p.proved(), "`in_sim`: {p:?}");
    assert_eq!(p.bodies.len(), 3, "{p:?}");
}

/// Plan stage DEADCAP (ADR 0017): a perform through a capability whose
/// handler ended stops the run. The facts of a run outside the handler of
/// a capture go on after the run node, so they are full: the function that
/// runs the closure, its maker and their caller get the proofs. W0313
/// rejects the program at the `handle`.
#[test]
fn a_run_outside_the_handler_of_a_capture_gets_the_proofs() {
    let src = "effect Log { fn log(msg: String) }\n\
        fn leak() -> fn() {\n\
        handle Log { fn log(m) { resume(()) } } in { let f = || log(\"late\"); f }   //~ W0313\n\
        }\n\
        fn run_leaked() {\n\
        let g = leak()\n\
        g()\n\
        }\n\
        fn main() { run_leaked() }\n";
    let c = check_source("t.wf", src, Options::from_markers(src));
    assert!(c.diags.iter().any(|d| d.code == "W0313"), "{:?}", c.diags);
    for f in ["leak", "run_leaked", "main"] {
        let p = fn_proof(src, f);
        assert!(p.proved(), "`{f}` has no proof: {:?}", p.first_unproved());
    }
}

/// A closure with a `Kont` capture that runs through a function value of
/// the interface of another component (a parameter, a field, a value that
/// a callee gives back): the note of the run goes to the maker
/// (`clause::note_kont` in `apply::closure_sigma`, at the node of the
/// maker that applies the `runs` of the callee). The component that runs
/// the value has facts of an interface value, as for each other value of
/// a caller, and the parameter seed does not take a `Kont` closure
/// (`transfer::seed_fn`). So the callees get the proofs, and the makers
/// stay out. With no other error, the program is refused (W0708) and has
/// no proofs (`docs/plan/core-ir.md` 6, "Continuation closures through a
/// function value").
#[test]
fn a_continuation_closure_through_a_value_keeps_its_maker_out() {
    let src = "effect Log { fn log(m: String) }\n\
        struct H { f: fn() }\n\
        fn mk_v() -> Vec<u64> { let v = Vec.new(); v.push(1); v }\n\
        fn twice(f: fn()) { f()\n f() }\n\
        fn run_field(h: H) { let f = h.f\n f() }\n\
        fn hold(f: fn(), r: &u64) { f()\n print(r + 1) }\n\
        fn by_twice() {\n\
        handle Log { fn log(m) {\n\
        let k = || resume(())\n\
        twice(k)   //~ W0502\n\
        } } in log(\"a\")\n\
        }\n\
        fn by_field() {\n\
        handle Log { fn log(m) {\n\
        let k = || resume(())\n\
        run_field(H { f: k })   //~ W0502\n\
        } } in log(\"b\")\n\
        }\n\
        fn by_hold() {\n\
        let v = mk_v()\n\
        handle Log { fn log(m) {\n\
        let r = &v[0]\n\
        let k = || resume(())\n\
        hold(k, r)\n\
        } } in { log(\"c\")\n v.clear() }\n\
        }\n\
        fn main() { by_hold() }\n";
    let c = check_source("t.wf", src, Options::from_markers(src));
    let n = c.diags.iter().filter(|d| d.code == "W0502").count();
    assert_eq!(n, 2, "{:?}", c.diags);
    assert!(!c.refused(), "{:?}", c.diags);
    let cov = coverage(&c);
    let get = |name: &str| {
        cov.functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("no function `{name}`"))
    };
    for f in ["twice", "run_field", "hold"] {
        let p = get(f);
        assert!(p.proved(), "`{f}` has no proof: {:?}", p.first_unproved());
    }
    for f in ["by_twice", "by_field", "by_hold"] {
        let (_, _, why) = get(f)
            .first_unproved()
            .unwrap_or_else(|| panic!("`{f}` has a proof"));
        assert!(
            why.reason()
                .contains(weft_sema::analysis::clause::KONT_CAPTURED),
            "`{f}`: {}",
            why.reason()
        );
    }
    // With no other error, the facts of `by_hold` miss the change of `v`
    // that the `resume` runs while `hold` keeps `r`: the program is refused.
    let alone = "effect Log { fn log(m: String) }\n\
        fn mk_v() -> Vec<u64> { let v = Vec.new(); v.push(1); v }\n\
        fn hold(f: fn(), r: &u64) { f()\n print(r + 1) }\n\
        fn by_hold() {\n\
        let v = mk_v()\n\
        handle Log { fn log(m) {\n\
        let r = &v[0]\n\
        let k = || resume(())\n\
        hold(k, r)\n\
        } } in { log(\"c\")\n v.clear() }\n\
        }\n\
        fn main() { by_hold() }\n";
    let c = check_source("t.wf", alone, Options::from_markers(alone));
    assert!(c.refused(), "{:?}", c.diags);
    assert!(coverage(&c).functions.is_empty());
}

/// The source of the corpus program `name`.
fn corpus_program(name: &str) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    fs::read_to_string(root.join("tests/programs").join(name)).expect("the program is readable")
}

/// W0302, W0502 and W0503 in the effects certificate. The mirror has a
/// token for an affine value and for a `once` value (`proofs/effects/src/affine.rs`),
/// so the model rejects a use after a move, a second run and a `once` value
/// live across a `multi` operation: the effects check of the mirror fails.
/// A use of a linear value consumes its slot, so the model rejects a use of
/// a moved linear value too. A reference or an argument into a `!Move`
/// value holds its token across the `multi` operation (the second and the
/// third rules of W0503). Each clean twin is proved.
#[test]
fn a_use_after_move_or_a_value_live_across_multi_is_not_proved() {
    use weft_check::proof::{Unproved, EFF_REST_FAILS};
    let by_model = |src: &str, f: &str| {
        let p = fn_proof(src, f);
        assert!(
            p.bodies.iter().any(|b| matches!(
                &b.effects,
                Err(Unproved::Rejected(r)) if r.starts_with("the effects check fails")
            )),
            "`{f}`: {p:?}"
        );
    };
    let proved = |src: &str, f: &str| {
        let p = fn_proof(src, f);
        assert_eq!(p.proved_by(Cert::Effects), p.bodies.len(), "`{f}`: {p:?}");
    };
    // W0302: an affine value used after a move.
    let src = corpus_program("23_fip_more.wf");
    by_model(&src, "twice_used");
    proved(&src, "twice");
    // W0502: a `once` closure called twice.
    let src = corpus_program("193_value_runs_once_value.wf");
    by_model(&src, "twice_through_g");
    proved(&src, "once_through_g");
    // W0503: a `!Move` value live across a `multi` operation, at a node of
    // the body and at a node in no body.
    let src = corpus_program("125_multi_values.wf");
    by_model(&src, "immovable");
    proved(&src, "immovable_after");
    let p = fn_proof(&src, "resource_temporary");
    assert_eq!(
        p.bodies[0].effects,
        Err(Unproved::Outside(EFF_REST_FAILS.into())),
        "{p:?}"
    );
    // W0503, second and third rules: a reference and an argument into a
    // `!Move` value.
    by_model(&src, "reference_into_immovable");
    by_model(&src, "argument_into_immovable");
    // W0302 and W0502 of a linear value: a moved transaction, and a
    // linear `once` closure run twice and given to a callee that runs it
    // twice.
    let src = corpus_program("04b_linear_bad.wf");
    by_model(&src, "twice");
    proved(&src, "fine");
    let src = corpus_program("14_tasks.wf");
    by_model(&src, "once_closure");
    let src = corpus_program("71_closure_modes.wf");
    by_model(&src, "given_to_twice");
}

/// A `for` loop over the elements of a buffer (`docs/plan/core-ir.md` 6,
/// "Loops over the elements of a buffer as built"). The iterator holds a
/// reference to the elements (`it = Iter(elems q)` is the borrow `&q[]`),
/// and each element that is not a scalar is a reference into them
/// (`e = next it` is a copy of the iterator). The elements of a slice have
/// no step in the facts, so a borrow of them does not change the group.
/// Each clean body is proved. A change of the buffer in the loop is W0301,
/// and the mirror rejects the body too.
#[test]
fn a_loop_over_the_elements_of_a_buffer_gets_the_proofs() {
    let src = "struct E { hp: u64 }\n\
        fn sum(es: &[E]) -> u64 { let t = 0\n for e in es[] { t += e.hp }\n t }\n\
        fn heal(es: &[E]) / mut(es[]) { for e in es[] { e.hp += 1 } }\n\
        fn sum_vec(v: &Vec<E>) -> u64 { let t = 0\n for e in v[] { t += e.hp }\n t }\n\
        fn first_big(v: &Vec<u64>) -> u64 { for x in v[] { if x > 10 { return x } }\n 0 }\n\
        fn local_loop() -> u64 {\n\
        let v = Vec.new()\n v.push(E { hp: 1 })\n\
        let t = 0\n for e in v[] { t += e.hp }\n t\n\
        }\n\
        fn grow(v: &Vec<E>) / mut(v) {\n\
        for e in v[] {   //~ W0301\n\
        v.push(E { hp: 2 })\n\
        print(e.hp)   //~ W0301\n\
        }\n\
        }\n\
        fn main() { print(local_loop()) }\n";
    for f in ["sum", "heal", "sum_vec", "first_big", "local_loop"] {
        let p = fn_proof(src, f);
        assert!(p.proved(), "`{f}` has no proof: {:?}", p.first_unproved());
    }
    let p = fn_proof(src, "grow");
    assert!(
        matches!(
            &p.bodies[0].borrowing,
            Err(weft_check::proof::Unproved::Rejected(r))
                if r.contains("a use of an invalid reference")
        ),
        "`grow`: {p:?}"
    );
}

/// A borrow through an `Rc` handle (B1rc, `proofs/borrowing/src/rc.rs`)
/// gets the proofs: the mirror borrows from the group root of the object
/// type, and `rc_ok` checks the side table of the handles. A change of
/// the object through the handle after the borrow is a W0301 error, and
/// the mirror rejects it too.
#[test]
fn a_borrow_through_an_rc_handle_gets_the_proofs() {
    let src = "struct Node { value: u64, tags: Vec<u64> }\n\
        fn keep(a: Rc<Node>) / mut(Node) {\n\
        let first = &a.tags[0]\n\
        a.value = 3\n\
        print(first)\n\
        }\n\
        fn clear(a: Rc<Node>) / mut(Node) {\n\
        let first = &a.tags[0]\n\
        a.tags.clear()\n\
        print(first)   //~ W0301\n\
        }\n\
        fn main() { }\n";
    let p = fn_proof(src, "keep");
    assert!(p.proved(), "`keep` has no proof: {:?}", p.first_unproved());
    let p = fn_proof(src, "clear");
    assert!(
        matches!(
            &p.bodies[0].borrowing,
            Err(weft_check::proof::Unproved::Rejected(r))
                if r.contains("a use of an invalid reference")
        ),
        "`clear`: {p:?}"
    );
}

/// B1rc has no move of a handle. A call with a mutable argument that is a
/// reference to the handle itself can take the object away (`fp_handle`).
/// So the glue gives the node that moves a handle that the body borrows
/// through such an argument, and `ir_rc::rc_moves_ok` accepts the move
/// there (else the body is out with `proof::RC_MOVED`). A new value of the
/// handle is a change of its root group, which B1rc models too. Both
/// bodies get the proofs.
#[test]
fn a_move_of_a_borrowed_rc_handle_and_a_new_value_get_the_proofs() {
    let src = "struct Node { value: u64, tags: Vec<u64> }\n\
        fn take(h: Rc<Node>) { }\n\
        fn moved(a: Rc<Node>) / mut(Node) {\n\
        let first = &a.tags[0]\n\
        print(first)\n\
        let b = a\n\
        take(b)\n\
        }\n\
        fn renewed() / mut(Node) {\n\
        let h = Rc.new(Node { value: 1, tags: Vec.new() })\n\
        h.tags.push(1)\n\
        let r = &h.tags[0]\n\
        print(r)\n\
        h = Rc.new(Node { value: 2, tags: Vec.new() })\n\
        h.tags.push(2)\n\
        let r2 = &h.tags[0]\n\
        print(r2)\n\
        }\n\
        fn main() { }\n";
    let p = fn_proof(src, "moved");
    assert!(p.proved(), "`moved` has no proof: {:?}", p.first_unproved());
    let p = fn_proof(src, "renewed");
    assert!(
        p.proved(),
        "`renewed` has no proof: {:?}",
        p.first_unproved()
    );
}

/// A `multi` resume runs the code after a suspension point again: the facts
/// have an edge from `Post` of the `handle` to a `Copy` node of the clause
/// node, then to its `Ret` (`reentry_edges`). The `Copy` node is in no body.
/// So the clause body keeps its nodes after the node, the entry body does
/// not get them, and each body gets the borrowing proof.
///
/// The guard: the code before the `Copy` node must invalidate no reference
/// that the clause uses. In `value_multi` the rest of the function clears
/// `v`, and the clause runs again and reads `r` (W0301 on the facts only
/// through the `Copy` node). Its clause body is out.
#[test]
fn a_clause_that_a_multi_resume_runs_again_keeps_its_nodes() {
    let src = "effect Choice { multi fn choose() -> bool }\n\
        effect Log { fn log(msg: String) }\n\
        effect Pick { multi fn pick() -> u64 }\n\
        effect Run { multi fn run(g: fn()) }\n\
        fn resume_first() / Choice {\n\
        handle Log {\n\
        fn log(m) {\n\
        resume(())\n\
        let b = choose()\n\
        }\n\
        } in log(\"x\")\n\
        }\n\
        fn value_multi_ok(v: &Vec<u64>) / Pick, mut(v) {\n\
        let r = &v[0]\n\
        handle Run { fn run(g) { g()\n print(r)\n resume(()) } } in { run(|| print(pick())) }\n\
        print(v.len())\n\
        }\n\
        fn value_multi(v: &Vec<u64>) / Pick, mut(v) {\n\
        let r = &v[0]\n\
        handle Run { fn run(g) { g()\n print(r)   //~ W0301\n resume(()) } } in { run(|| print(pick())) }\n\
        v.clear()\n\
        }\n\
        fn main() {}\n";
    for f in ["resume_first", "value_multi_ok"] {
        let p = fn_proof(src, f);
        assert!(p.bodies.len() > 1, "`{f}`: {p:?}");
        for (k, b) in p.bodies.iter().enumerate() {
            assert!(b.borrowing.is_ok(), "`{f}` body {k}: {:?}", b.borrowing);
        }
    }
    let p = fn_proof(src, "value_multi");
    let out: Vec<&str> = p
        .bodies
        .iter()
        .filter_map(|b| {
            b.borrowing
                .as_ref()
                .err()
                .map(weft_check::proof::Unproved::reason)
        })
        .collect();
    assert_eq!(
        out,
        ["an edge into the body from nodes that invalidate its references"],
        "{p:?}"
    );
}

/// A linear value that is live at a join on one path only: the variable
/// holds `None` on the other path (`live_linear` is a may analysis). The
/// checker accepts the function. Before, the effects mirror rejected it (a
/// disagreement): the state of the slot was not the same on the two edges
/// into the join. The edge from the empty path acquires the value now.
#[test]
fn a_linear_value_live_on_one_path_into_a_join_gets_the_effects_proof() {
    let src = "linear struct Tx { id: u64 }\n\
        on abort = rollback\n\
        fn rollback(tx: Tx) { let Tx(i) = tx }\n\
        fn begin(n: u64) -> Tx { Tx { id: n } }\n\
        fn eat(o: Option<Tx>) { match o { Some(x) => rollback(x), None => () } }\n\
        fn maybe_new(c: bool) {\n\
        let t: Option<Tx> = None\n\
        if c { t = Some(begin(2)) }\n\
        eat(t)\n\
        }\n\
        fn main() { maybe_new(true) }\n";
    let p = fn_proof(src, "maybe_new");
    assert!(p.proved(), "no proof: {:?}", p.first_unproved());
}

/// The bodies of the programs of the interpreter tests
/// (`crates/weft-interp/tests/programs`) with no proof whose function the
/// checker accepts, at the last count: the soundness gap of these
/// programs. The test of the corpus above does not read them. Two bodies,
/// both for the borrowing certificate: `multi_heap.wf` `explore` ("a kill
/// that is not a binding or the end of a version") and `places.wf` `main`
/// ("a change of a place with no reference to it"). When a change closes a
/// part of the gap, remove its entry.
const INTERP_GAP: [(&str, &str); 2] = [("multi_heap.wf", "explore"), ("places.wf", "main")];

#[test]
fn the_gap_of_the_interpreter_programs_does_not_grow() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut paths: Vec<_> = fs::read_dir(root.join("crates/weft-interp/tests/programs"))
        .expect("the programs exist")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "wf"))
        .collect();
    paths.sort();
    let mut gap = Vec::new();
    for path in paths {
        let src = fs::read_to_string(&path).expect("the program is readable");
        let name = path
            .file_name()
            .map_or_else(String::new, |n| n.to_string_lossy().into_owned());
        let c = check_source(&name, &src, Options::from_markers(&src));
        let cov = coverage(&c);
        for (j, k, class) in cov.classes(&c) {
            if class.is_gap() {
                let f = &cov.functions[j];
                let why: Vec<String> = f.bodies[k]
                    .unproved()
                    .map(|(cert, u)| format!("{} {}: {}", cert.name(), u.kind(), u.reason()))
                    .collect();
                eprintln!("gap: {name} `{}` body {k}: {}", f.name, why.join("; "));
                gap.push((name.clone(), f.name.clone()));
            }
        }
    }
    let known: Vec<(String, String)> = INTERP_GAP
        .iter()
        .map(|&(p, f)| (p.to_string(), f.to_string()))
        .collect();
    let new: Vec<_> = gap.iter().filter(|g| !known.contains(g)).collect();
    assert!(new.is_empty(), "new bodies in the gap: {new:?}");
    assert_eq!(gap.len(), INTERP_GAP.len(), "the gap: {gap:?}");
}

/// Track P, item T12: the verified `cert::borrowing_cert` computes the
/// homes of a mirror from the pairs of the glue (`ir_held::mirror_homes`).
/// The body `through` is proved with the pairs of the glue. With one more
/// pair that gives a mirror variable the home of another variable of the
/// facts, no homes fit `spec_homes_of`, so the body is not proved
/// (`Homes`). Before, the glue gave no home to each variable in this case,
/// and the certificate did not see it.
///
/// Trusted-base item T5: with one more pair that gives a variable of the
/// facts a home that is not the root of its owner, the check
/// `ir_held::homes_owned` refuses the body (`Owners`). With one more pair
/// of a variable of the facts with no owner row and no home, for a mirror
/// variable with a home, `homes_owned` accepts the pairs, but
/// `mirror_homes` refuses them (`Homes`): a pair with no home is a claim
/// too. Before, the certificate gave only the pairs with a home to
/// `mirror_homes` (`ir_held::named_pairs`), and the body was proved.
#[test]
fn a_body_whose_pairs_give_two_homes_is_not_proved() {
    use weft_verified::cert::{borrowing_cert, BorrowBody, BorrowVerdict};
    let src = "struct Entity { hp: i32 }
struct World { entities: Vec<Entity> }

fn through(w: &World) {
    let o = Some(&w.entities[0])
    let p = &o
    match p { Some(e) => print(e.hp), None => {} }
}
";
    let c = check_source("homes.wf", src, Options::from_markers(src));
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let comp = comps
        .iter()
        .find(|k| k.facts.name == "through")
        .expect("a component of the function");
    let mut pruned = comp.facts.clone();
    weft_sema::factgen::prune::prune(&mut pruned);
    let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
    let gen_after = weft_check::invalidated_at(&pruned).expect("the facts are well formed");
    let rows = |g: &std::collections::BTreeSet<(weft_facts::VarId, weft_facts::NodeId)>| {
        g.iter()
            .map(|&(v, n)| (v.index(), n.index()))
            .collect::<Vec<_>>()
    };
    let graph = weft_check::proof::fact_graph(&comp.facts, &gen).expect("the copy of the rows");
    // The glue builds the mirrors again for each run: a mirror has no
    // `Clone`.
    // 0: the pairs of the glue; 1: one more pair with the home of another
    // variable of the facts; 2: one more pair with a wrong home; 3: one more
    // pair of a variable of the facts with no owner row and no home.
    let all_rows = comp.facts.rows();
    let free = (0..=all_rows.owner.len())
        .find(|w| !all_rows.owner.iter().any(|o| o.1 == *w))
        .expect("a variable with no owner row");
    let run = |extra: u8| {
        let ms =
            weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
        let maps: Vec<_> = ms
            .iter()
            .map(|one| weft_sema::factgen::embed::refinement(&graph, one).expect("a map"))
            .collect();
        let bodies: Vec<BorrowBody> = ms
            .into_iter()
            .map(|one| {
                let keys = weft_sema::factgen::stores::ir_stores(&prog.program, comp, &one.keys);
                let stores =
                    weft_sema::factgen::stores::to_verified(&prog.program, comp, &one, &keys);
                let (mut pairs, mut vars) = (one.pairs, one.home_vars);
                let i = pairs
                    .iter()
                    .position(|p| p.1.is_some())
                    .expect("a pair with a home");
                let (v, h) = pairs[i];
                if extra == 1 {
                    let j = pairs
                        .iter()
                        .position(|p| p.1.is_some() && p.1 != h)
                        .expect("a pair with another home");
                    pairs.push((v, pairs[j].1));
                    vars.push(vars[j]);
                }
                if extra == 2 {
                    pairs.push((v, h.map(|x| x + 1)));
                    vars.push(vars[i]);
                }
                if extra == 3 {
                    pairs.push((v, None));
                    vars.push(free);
                }
                BorrowBody {
                    mirror: one.mirror.ok(),
                    rc: one.rc,
                    pairs,
                    vars,
                    stores,
                }
            })
            .collect();
        borrowing_cert(
            &comp.facts.rows(),
            &rows(&gen),
            &pruned.rows(),
            &rows(&gen_after),
            &bodies,
            &maps,
        )
        .map(|c| c.verdicts)
        .ok()
    };
    assert_eq!(run(0), Some(vec![BorrowVerdict::Proved]));
    assert_eq!(run(1), Some(vec![BorrowVerdict::Homes]));
    assert_eq!(run(2), Some(vec![BorrowVerdict::Owners]));
    assert_eq!(run(3), Some(vec![BorrowVerdict::Homes]));
}

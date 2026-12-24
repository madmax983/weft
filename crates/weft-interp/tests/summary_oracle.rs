//! The summary oracle (plan stage F13, `docs/ir.md` 8.5, A3).
//!
//! With `RunOptions::fact_oracle`, the IR engine also checks the summaries
//! that the facts apply at each run node: each place of a frame that a
//! callee (or a closure, or a callee of a callee) changes or reads while the
//! frame waits at the run node must be inside the facts of that node
//! (`mutates_at` or `lends_mut` for a change, `reads_at` for a read). The
//! tests here check:
//!
//! - a summary that a test breaks by hand (a `muts` place, and a `reads`
//!   place, removed at the run node of the caller) makes the run fail with
//!   the summary oracle, and the facts of the generator pass;
//! - stored function values (stage F13: behind a reference, in a `Vec`, in
//!   an `rc` object) that a callee runs pass;
//! - the oracle checks the runs (its count is not zero).

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, missing_docs)]

use weft_check::{check_source, Checked};
use weft_facts::FnFacts;
use weft_interp::{run_main_with_facts, RunOptions};
use weft_sema::Options;

/// Checks `src` with the groups A, B and C on.
fn check_abc(src: &str) -> Checked {
    let opts = Options {
        ir_groups: weft_sema::Groups::parse("ABC").unwrap(),
        ..Options::default()
    };
    check_source("test.wf", src, opts)
}

/// The options of a run with the fact oracle and the memory oracle.
fn opts() -> RunOptions {
    RunOptions {
        fact_oracle: true,
        oracle: true,
        max_steps: Some(10_000_000),
        workers: 1,
        ..RunOptions::default()
    }
}

/// A callee that changes and reads a place of the caller.
const GROW: &str = "struct W { xs: Vec<u64>, n: u64 }\n\
    fn grow(w: &W) / mut(w.xs) { w.xs.push(w.n) }\n\
    fn main() {\n\
    let w = W { xs: Vec.new(), n: 3 }\n\
    grow(&w)\n\
    print(w.xs.len())\n\
    }\n";

/// The summary oracle of a run of `src` whose facts `edit` changes: the
/// facts as the generator gives them pass, and the edited facts fail.
fn broken(src: &str, edit: fn(&mut FnFacts)) -> String {
    let c = check_abc(src);
    assert!(c.ok(), "{:?}", c.diags);
    let ok = run_main_with_facts(&c, &opts(), |_| {});
    let report = match ok {
        Ok(o) => o.fact_oracle.expect("a fact oracle report"),
        Err(e) => panic!("{}", e.message),
    };
    assert!(report.summary > 0, "the summary oracle checked nothing");
    match run_main_with_facts(&c, &opts(), edit) {
        Ok(_) => panic!("the broken summary passes"),
        Err(e) => e.message,
    }
}

/// The nodes of the facts of `main` whose label is `callee` (its run nodes).
fn run_nodes(f: &FnFacts, callee: &str) -> Vec<weft_facts::NodeId> {
    if f.name != "main" {
        return Vec::new();
    }
    f.nodes
        .iter()
        .enumerate()
        .filter(|(_, n)| n.label == callee)
        .map(|(i, _)| weft_facts::NodeId(u32::try_from(i).unwrap()))
        .collect()
}

#[test]
fn a_missing_muts_place_of_an_applied_summary_fails_the_summary_oracle() {
    let m = broken(GROW, |f| {
        let ns = run_nodes(f, "grow");
        f.mutates_at.retain(|(n, _)| !ns.contains(n));
        f.lends_mut.retain(|(n, _)| !ns.contains(n));
    });
    assert!(m.starts_with("summary oracle (A3)"), "{m}");
    assert!(m.contains("write"), "{m}");
}

#[test]
fn a_missing_reads_place_of_an_applied_summary_fails_the_summary_oracle() {
    // The read of the argument temporary stays: C5 of `main` checks it.
    let m = broken(GROW, |f| {
        let ns = run_nodes(f, "grow");
        let drop: Vec<(weft_facts::NodeId, weft_facts::PlaceId)> = f
            .reads_at
            .iter()
            .filter(|&&(n, q)| ns.contains(&n) && f.place(q).display.starts_with('w'))
            .copied()
            .collect();
        f.reads_at.retain(|x| !drop.contains(x));
    });
    assert!(m.starts_with("summary oracle (A3)"), "{m}");
    assert!(m.contains("read"), "{m}");
}

#[test]
fn a_missing_muts_place_of_a_closure_summary_fails_the_summary_oracle() {
    // A closure changes a captured variable: the run node of the closure in
    // `main` applies its summary.
    let src = "fn main() {\n\
        let v: Vec<u64> = Vec.new()\n\
        let k = || v.push(1)\n\
        k()\n\
        print(v.len())\n\
        }\n";
    let m = broken(src, |f| {
        let ns = run_nodes(f, "k");
        f.mutates_at.retain(|(n, _)| !ns.contains(n));
        f.lends_mut.retain(|(n, _)| !ns.contains(n));
    });
    assert!(m.starts_with("summary oracle (A3)"), "{m}");
}

#[test]
fn stored_function_values_pass_the_summary_oracle() {
    // Stage F13: a closure behind a reference, in a `Vec` behind a
    // reference, and in an `rc` object, that a callee stores and a callee
    // runs.
    let src = "struct W { xs: Vec<u64> }\n\
        struct Cb { f: fn() }\n\
        struct Hook { f: fn() }\n\
        fn keep(f: fn(), cb: &Cb) / mut(cb.f) { cb.f = f }\n\
        fn reg(cb: &Cb, w: &W) / mut(cb.f, w.xs) { cb.f = || w.xs.push(2) }\n\
        fn run_cb(cb: &Cb) { let g = cb.f\n g() }\n\
        fn add(fs: &Vec<fn()>, w: &W) / mut(fs, w.xs) { fs.push(|| w.xs.push(3)) }\n\
        fn run_all(fs: &Vec<fn()>) { let i = 0\n while i < fs.len() { let f = fs[i]\n f()\n i += 1 } }\n\
        fn set_hook(h: Rc<Hook>) / mut(Hook) { h.f = || print(4) }\n\
        fn run_hook(h: Rc<Hook>) { let g = h.f\n g() }\n\
        fn main() {\n\
        let w = W { xs: Vec.new() }\n\
        let cb = Cb { f: || print(0) }\n\
        keep(|| w.xs.push(1), &cb)\n\
        run_cb(&cb)\n\
        reg(&cb, &w)\n\
        run_cb(&cb)\n\
        let fs: Vec<fn()> = Vec.new()\n\
        add(&fs, &w)\n\
        run_all(&fs)\n\
        let h = Rc.new(Hook { f: || print(5) })\n\
        set_hook(h.clone())\n\
        run_hook(h.clone())\n\
        print(w.xs.len())\n\
        }\n";
    let c = check_abc(src);
    assert!(c.ok(), "{:?}", c.diags);
    let o = run_main_with_facts(&c, &opts(), |_| {}).unwrap_or_else(|e| panic!("{}", e.message));
    let r = o.fact_oracle.expect("a fact oracle report");
    assert!(r.skipped.is_none(), "{:?}", r.skipped);
    assert!(r.summary > 0, "{r:?}");
}

/// The facts of `main` with no `points_into` of the variable `var` into a
/// place whose text starts with `into`.
fn drop_points(f: &mut FnFacts, var: &str, into: &str) {
    if f.name != "main" {
        return;
    }
    let drop: Vec<(weft_facts::VarId, weft_facts::PlaceId)> = f
        .points_into
        .iter()
        .filter(|&&(v, q)| f.var(v).name == var && f.place(q).display.starts_with(into))
        .copied()
        .collect();
    assert!(!drop.is_empty(), "no points_into({var}, {into}..)");
    f.points_into.retain(|x| !drop.contains(x));
}

#[test]
fn a_missing_put_fns_place_of_a_closure_in_a_field_fails_the_summary_oracle() {
    // Part `put_fns`: `reg` puts a closure that points into `w` into `cb.f`
    // (review of stage F13, `so02`): the variable of `cb` must point into
    // `w`.
    let src = "struct Entity { hp: i32 }\n\
        struct World { entities: Vec<Entity> }\n\
        struct Cb { f: fn() }\n\
        fn noop() { print(0) }\n\
        fn reg(cb: &Cb, w: &World) / mut(cb.f, w.entities) { cb.f = || w.entities.clear() }\n\
        fn run_ref(cb: &Cb) { let g = cb.f\n g() }\n\
        fn main() {\n\
        let w = World { entities: Vec.new() }\n\
        w.entities.push(Entity { hp: 1 })\n\
        let cb = Cb { f: noop }\n\
        reg(&cb, &w)\n\
        run_ref(&cb)\n\
        print(w.entities.len())\n\
        }\n";
    let m = broken(src, |f| drop_points(f, "cb", "w"));
    assert!(m.starts_with("summary oracle (A3)"), "{m}");
    assert!(m.contains("puts a reference"), "{m}");
}

#[test]
fn a_missing_puts_place_of_an_rc_object_fails_the_summary_oracle() {
    // Part `puts`: `fill_self` puts a reference into `Cache.data[]` into
    // `Cache.refs` (review of stage F13, `so03`): the heap slot of the group
    // must point into it.
    let src = "struct Cache { refs: Vec<&u64>, data: Vec<u64> }\n\
        fn fill_self(c: Rc<Cache>) / mut(Cache) {\n\
        c.data.push(7)\n\
        c.refs.push(&c.data[0])\n\
        }\n\
        fn read0(c: Rc<Cache>) { let r = c.refs[0]\n print(r + 0) }\n\
        fn main() / mut(Cache) {\n\
        let c = Rc.new(Cache { refs: Vec.new(), data: Vec.new() })\n\
        fill_self(c.clone())\n\
        read0(c.clone())\n\
        }\n";
    let m = broken(src, |f| {
        drop_points(f, "value in `Cache.refs`", "Cache.data");
    });
    assert!(m.starts_with("summary oracle (A3)"), "{m}");
    assert!(m.contains("puts a reference"), "{m}");
}

#[test]
fn a_missing_put_fns_place_of_a_closure_in_a_vec_fails_the_summary_oracle() {
    // Part `put_fns`: `add_own` pushes a closure that points into `w` into
    // `fs` (review of stage F13, `so04`).
    let src = "struct Entity { hp: i32 }\n\
        struct World { entities: Vec<Entity> }\n\
        fn add_own(fs: &Vec<fn()>, w: &World) / mut(fs, w.entities) { fs.push(|| print(w.entities.len())) }\n\
        fn run_all(fs: &Vec<fn()>) { let i = 0\n while i < fs.len() { let f = fs[i]\n f()\n i += 1 } }\n\
        fn main() {\n\
        let w = World { entities: Vec.new() }\n\
        w.entities.push(Entity { hp: 1 })\n\
        let fs: Vec<fn()> = Vec.new()\n\
        add_own(&fs, &w)\n\
        run_all(&fs)\n\
        }\n";
    let m = broken(src, |f| drop_points(f, "fs", "w"));
    assert!(m.starts_with("summary oracle (A3)"), "{m}");
    assert!(m.contains("puts a reference"), "{m}");
}

#[test]
fn the_report_counts_what_the_summary_oracle_does_not_check() {
    // A callee writes its own locals: the frame below cannot name them.
    let c = check_abc(GROW);
    let o = run_main_with_facts(&c, &opts(), |_| {}).unwrap_or_else(|e| panic!("{}", e.message));
    let r = o.fact_oracle.expect("a fact oracle report");
    assert!(r.summary > 0, "{r:?}");
    assert!(r.summary_unnamed > 0, "{r:?}");
}

#[test]
fn a_closure_that_captures_a_local_by_reference_and_that_a_callee_stores_passes() {
    // The closure points into the cell root `w (cell)` in the facts; the run
    // gives the place of `w` (review rows `fc/c20`, `fc/c21` of stage F12,
    // which failed the first form of the check of `put_fns`). Without the
    // `points_into` of the cell, the check fails.
    let src = "struct W { xs: Vec<u64> }\n\
        fn put(out: &Vec<fn()>, f: fn()) / mut(out) { out.push(f) }\n\
        fn run_all(fs: &Vec<fn()>) { let i = 0\n while i < fs.len() { let f = fs[i]\n f()\n i += 1 } }\n\
        fn main() {\n\
        let w = W { xs: Vec.new() }\n\
        w.xs.push(1)\n\
        let fs: Vec<fn()> = Vec.new()\n\
        put(&fs, || print(w.xs.len()))\n\
        run_all(&fs)\n\
        }\n";
    let m = broken(src, |f| drop_points(f, "fs", "w"));
    assert!(m.starts_with("summary oracle (A3)"), "{m}");
    assert!(m.contains("puts a reference"), "{m}");
}

#[test]
fn a_value_that_a_body_runs_and_that_no_caller_gives_passes_the_summary_oracle() {
    // Follow-up F13.2: `rp` runs a closure that `mk_call` made and that holds
    // `push1`, and `rb` runs a local that a closure gives a new value. The
    // changes of `w.xs` reach the summaries of `rp` and `rb` (before the fix
    // the run nodes in `main` had no `mutates_at` or `lends_mut` for them).
    let src = "struct W { xs: Vec<u64> }\n\
        fn push1(w: &W) { w.xs.push(1) }\n\
        fn noop(w: &W) {}\n\
        fn mk_call(g: fn(&W), w: &W) -> fn() { || g(w) }\n\
        fn call0(f: fn()) { f() }\n\
        fn rp(w: &W) { let f = mk_call(push1, w)\n f() }\n\
        fn rp_callee(w: &W) { let f = mk_call(push1, w)\n call0(f) }\n\
        fn rb(w: &W) { let g = noop\n let set = || { g = push1 }\n set()\n g(w) }\n\
        fn main() {\n\
        let w = W { xs: Vec.new() }\n\
        rp(&w)\n\
        rp_callee(&w)\n\
        rb(&w)\n\
        print(w.xs.len())\n\
        }\n";
    let c = check_abc(src);
    assert!(c.ok(), "{:?}", c.diags);
    let o = run_main_with_facts(&c, &opts(), |_| {}).unwrap_or_else(|e| panic!("{}", e.message));
    let r = o.fact_oracle.expect("a fact oracle report");
    assert!(r.summary > 0, "{r:?}");
}

/// Checks `src` with the groups A to D on.
fn check_abcd(src: &str) -> Checked {
    let opts = Options {
        ir_groups: weft_sema::Groups::parse("ABCD").unwrap(),
        ..Options::default()
    };
    check_source("test.wf", src, opts)
}

/// Removes the `lends_mut` and `releases_at` facts of each `resume` node.
fn no_resume_summary(f: &mut FnFacts) {
    let resumes: Vec<weft_facts::NodeId> = f
        .nodes
        .iter()
        .enumerate()
        .filter(|(_, n)| n.kind == "resume" && n.label == "resume")
        .map(|(i, _)| weft_facts::NodeId(u32::try_from(i).unwrap()))
        .collect();
    f.lends_mut.retain(|(n, _)| !resumes.contains(n));
    f.releases_at.retain(|(n, _)| !resumes.contains(n));
}

/// A4 (plan stage F17, review of group D): the oracle runs `src` with the
/// groups A to D. The facts of the generator pass, and A4 checked a hit.
/// With no summary at the `resume` nodes, the run fails with A4.
fn broken_resume(src: &str) -> String {
    let c = check_abcd(src);
    assert!(c.ok(), "{:?}", c.diags);
    let report = match run_main_with_facts(&c, &opts(), |_| {}) {
        Ok(o) => o.fact_oracle.expect("a fact oracle report"),
        Err(e) => panic!("{}", e.message),
    };
    assert!(report.resume > 0, "A4 checked nothing: {report:?}");
    match run_main_with_facts(&c, &opts(), no_resume_summary) {
        Ok(_) => panic!("the broken summary of the `resume` passes"),
        Err(e) => e.message,
    }
}

/// The clause holds a reference into an element across its `resume`, and
/// the rest of the handled body writes the element. The `resume` node
/// lends the place.
const RESUME_WRITE: &str = "effect Peek { fn peek() }\n\
    fn main() {\n\
    let v = Vec.new()\n\
    v.push(1)\n\
    handle Peek { fn peek() { let y = &v[0]; resume(()); print(y + 1) } } in {\n\
    peek()\n\
    v[0] = 5\n\
    }\n\
    }\n";

/// A `multi` re-run copies the frame of the inner clause that waits at its
/// `resume` (D-COPY-WAIT): the write after the inner `handle` runs while the
/// copy waits.
const RESUME_COPY: &str = "effect Pick { multi fn pick() -> bool }\n\
    effect Op { fn op() }\n\
    fn main() {\n\
    let v = Vec.new()\n\
    v.push(1)\n\
    handle Pick { fn pick() { resume(true); resume(false) } } in {\n\
    handle Op { fn op() { let y = &v[0]; resume(()); print(y + 1) } } in {\n\
    op()\n\
    let b = pick()\n\
    print(b)\n\
    }\n\
    v[0] = 3\n\
    }\n\
    }\n";

#[test]
fn a_missing_summary_of_a_resume_fails_the_resume_cover() {
    let m = broken_resume(RESUME_WRITE);
    assert!(m.starts_with("summary oracle (A4)"), "{m}");
}

#[test]
fn a_missing_summary_of_a_resume_fails_the_resume_cover_of_a_copied_frame() {
    let m = broken_resume(RESUME_COPY);
    assert!(m.starts_with("summary oracle (A4)"), "{m}");
}

/// A `multi` clause clears `v` between its two `resume`s while a copied
/// callee frame holds a reference into it (D-MULTI-MID of the second review
/// of group D). Each `resume` runs a copy of the frame of `g` again.
const MULTI_MID: &str = "effect Pick { multi fn pick() -> bool }\n\
    fn g(v: &Vec<i64>) / Pick {\n\
    let r = &v[0]\n\
    let b = pick()\n\
    print(r + 1)\n\
    }\n\
    fn main() {\n\
    let v = Vec.new()\n\
    v.push(1)\n\
    handle Pick { fn pick() { resume(true); v.clear(); resume(false) } } in {\n\
    g(&v)\n\
    }\n\
    }\n";

/// Removes the uses at each `Copy` node of a call.
fn no_copy_uses(f: &mut FnFacts) {
    let copies: Vec<weft_facts::NodeId> = f
        .nodes
        .iter()
        .enumerate()
        .filter(|(_, n)| n.kind == "call copy")
        .map(|(i, _)| weft_facts::NodeId(u32::try_from(i).unwrap()))
        .collect();
    f.uses.retain(|(_, n)| !copies.contains(n));
}

/// A4 of copies (plan stage F17.1): the run of a copy of a callee frame
/// whose reference the code before cleared needs a use at the `Copy` node
/// of the run node. The `ir` pipeline rejects the program there (W0301);
/// the run of its facts reaches the dangling read with no oracle failure.
/// With no use at the `Copy` node the oracle fails before the read.
#[test]
fn a_copy_of_a_callee_frame_needs_a_use_at_the_copy_node() {
    let c = check_abcd(MULTI_MID);
    assert!(
        c.diags
            .iter()
            .any(|d| d.code == weft_syntax::diag::Code::W0301),
        "{:?}",
        c.codes()
    );
    let m = match run_main_with_facts(&c, &opts(), |_| {}) {
        Ok(_) => panic!("the run of the copy passes"),
        Err(e) => e.message,
    };
    assert!(!m.contains("oracle (A4)"), "{m}");
    let m = match run_main_with_facts(&c, &opts(), no_copy_uses) {
        Ok(_) => panic!("the run of the copy passes"),
        Err(e) => e.message,
    };
    assert!(m.starts_with("summary oracle (A4)"), "{m}");
}

/// A function value runs in the handled body of a local handler of its
/// effect (D-FNVAL-ROW of the third review of group D). The value is a
/// function item: it runs with the handlers of the call, so the local
/// clause handles its `log` and clears `items` while `report` holds
/// `first`.
const FNVAL_ROW: &str = "effect Log { fn log(m: i64) }\n\
    fn report(items: &Vec<i64>) / Log {\n\
    let first = &items[0]\n\
    log(first + 0)\n\
    print(first + 1)\n\
    }\n\
    fn with_buffer(run: fn(&Vec<i64>) / Log, items: &Vec<i64>) / Log, mut(items) {\n\
    handle Log { fn log(m) { items.clear(); resume(()) } } in {\n\
    run(items)\n\
    }\n\
    }\n\
    fn main() {\n\
    let items = Vec.new()\n\
    items.push(5)\n\
    handle Log { fn log(m) { resume(()) } } in {\n\
    with_buffer(report, &items)\n\
    }\n\
    }\n";

/// Sends the effect `main.Log` past each `call` node that runs a clause
/// (`escapes_at` in place of `performs_at`): the facts of the hole
/// D-FNVAL-ROW before the fix.
fn no_clause_runs(f: &mut FnFacts) {
    let calls: Vec<weft_facts::NodeId> = f
        .performs_at
        .iter()
        .map(|&(n, _)| n)
        .filter(|n| f.nodes.get(n.index()).is_some_and(|x| x.kind == "call"))
        .collect();
    f.performs_at.retain(|(n, _)| !calls.contains(n));
    for n in calls {
        f.escapes_at.push((n, "main.Log".to_string()));
    }
}

/// A5 (plan stage F17.2): the run of a clause of a local handler from a
/// node whose facts send the effect past the function is a failure. The
/// facts of the generator run the clause at the run node of the function
/// value (W0312): the run reaches the dangling read with no failure of A5.
/// With the effect sent past the run node (the facts before the fix of
/// D-FNVAL-ROW), the oracle fails at the run node.
#[test]
fn a_clause_run_from_a_node_that_sends_the_effect_past_fails_the_clause_cover() {
    let c = check_abcd(FNVAL_ROW);
    assert!(
        c.diags
            .iter()
            .any(|d| d.code == weft_syntax::diag::Code::W0312),
        "{:?}",
        c.codes()
    );
    let m = match run_main_with_facts(&c, &opts(), |_| {}) {
        Ok(_) => panic!("the run of the clause passes"),
        Err(e) => e.message,
    };
    assert!(!m.contains("oracle (A5)"), "{m}");
    let m = match run_main_with_facts(&c, &opts(), no_clause_runs) {
        Ok(_) => panic!("the run of the clause passes"),
        Err(e) => e.message,
    };
    assert!(m.starts_with("clause oracle (A5)"), "{m}");
    assert!(m.contains("`with_buffer`"), "{m}");
}

/// A clause that resumes with a local of the site at its first location
/// (stage R0k-a): the read of the operand is code before the resume point,
/// so it runs at the node of the perform, not at `Post` of the `handle`.
/// The facts of the generator pass, and with the read of `k` gone from the
/// perform node the run fails.
#[test]
fn a_clause_that_resumes_with_a_site_local_reads_it_at_the_perform_node() {
    let src = "effect Get { fn get() -> u64 }\n\
        fn main() {\n\
        let k = 5\n\
        let h = handle Get { fn get() { resume(k) } } in { get() }\n\
        print(h)\n\
        }\n";
    let opts_d = Options::default();
    let c = check_source("test.wf", src, opts_d);
    assert!(c.ok(), "{:?}", c.diags);
    let ok = run_main_with_facts(&c, &opts(), |_| {});
    let report = match ok {
        Ok(o) => o.fact_oracle.expect("a fact oracle report"),
        Err(e) => panic!("{}", e.message),
    };
    assert!(report.summary > 0, "the summary oracle checked nothing");
    let broken = run_main_with_facts(&c, &opts(), |f| {
        let ns = run_nodes(f, "get");
        let drop: Vec<(weft_facts::NodeId, weft_facts::PlaceId)> = f
            .reads_at
            .iter()
            .filter(|&&(n, q)| ns.contains(&n) && f.place(q).display == "k")
            .copied()
            .collect();
        assert!(!drop.is_empty(), "no read of `k` at the perform node");
        f.reads_at.retain(|x| !drop.contains(x));
    });
    match broken {
        Ok(_) => panic!("the broken facts pass"),
        Err(e) => assert!(
            e.message.starts_with("summary oracle (A3)"),
            "{}",
            e.message
        ),
    }
}

/// HENV-SHADOW (probe `fixes/henv/q02_mk_in_outer_handler_ok`): `mk` is
/// called in the handled body of H, so its closure runs with H. The closure
/// runs in the handled body of the inner H2, and its `run` goes to H.
const HENV_SHADOW: &str = "effect Run { fn run(x: u64) }\n\
    fn mk() -> fn() / Run { || run(1) }\n\
    fn outer() {\n\
    let v = Vec.new()\n\
    v.push(1)\n\
    handle Run { fn run(x) { print(x)\n\
    resume(()) } } in {\n\
    let c = mk()\n\
    let r = &v[0]\n\
    handle Run { fn run(x) { resume(()) } } in { c() }\n\
    print(r)\n\
    }\n\
    }\n\
    fn main() { outer() }\n";

/// A5 for HENV-SHADOW: the clause of the outer handler H runs from the run
/// node of the closure, which is inside the handled body of the inner
/// handler H2 of the same effect. The facts of the generator run the
/// clauses of H and H2 at the run node, and pass. With the clause of H gone
/// from the run node (the facts before the fix: the effect went only to
/// H2), no node of `outer` runs the clause of H, and the oracle fails.
#[test]
fn a_clause_that_no_node_runs_fails_the_clause_cover() {
    let c = check_abcd(HENV_SHADOW);
    assert!(c.ok(), "{:?}", c.diags);
    let report = match run_main_with_facts(&c, &opts(), |_| {}) {
        Ok(o) => o.fact_oracle.expect("a fact oracle report"),
        Err(e) => panic!("{}", e.message),
    };
    assert!(report.clause > 0, "the clause oracle checked nothing");
    let broken = run_main_with_facts(&c, &opts(), |f| {
        if f.name != "outer" {
            return;
        }
        let runs: Vec<weft_facts::NodeId> = f
            .nodes
            .iter()
            .enumerate()
            .filter(|(_, n)| n.label == "c" && n.kind == "call")
            .map(|(i, _)| weft_facts::NodeId(u32::try_from(i).unwrap()))
            .collect();
        // The capability of H is the first one: H is the outer handler.
        let outer = f
            .performs_at
            .iter()
            .filter(|(n, _)| runs.contains(n))
            .map(|&(_, k)| k)
            .min()
            .expect("the run node runs a clause");
        let before = f.performs_at.len();
        f.performs_at
            .retain(|&(n, k)| !(runs.contains(&n) && k == outer));
        assert!(f.performs_at.len() < before);
    });
    match broken {
        Ok(_) => panic!("the facts with no run of the clause of H pass"),
        Err(e) => {
            assert!(e.message.starts_with("clause oracle (A5)"), "{}", e.message);
            assert!(e.message.contains("no node of the frames"), "{}", e.message);
        }
    }
}

// Issue #96 (stage O96): the site of a clause frame follows the resume
// event. A clause frame names its code with the nodes that run the clause
// until the continuation of its activation is resumed, and with `Post` of
// its `handle` after that event. Three readers use the site: A3
// (`begin_summary` and `check_summary`), D4 (`check_abort`, through the
// frame below a clause frame) and `FactOracle::enter` (a clause that the
// clause frame starts). The mutations M1 to M13 pin each reader.

/// The text of probe `name` of `tests/gate/probes/fixes/<set>`.
fn probe(set: &str, name: &str) -> String {
    let p = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes/fixes")
        .join(set)
        .join(format!("{name}.wf"));
    std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

/// Checks `src` with the default groups. The `ir`
/// pipeline checks it and accepts it.
fn checked(src: &str) -> Checked {
    let opts = Options::default();
    let c = check_source("test.wf", src, opts);
    assert!(c.ok(), "{:?}", c.diags);
    c
}

/// A run of `c` with the fact oracle and the facts that `edit` changes: the
/// report, or the message of the failure.
fn fo_run(
    c: &Checked,
    edit: impl Fn(&mut FnFacts) + Sync,
) -> Result<weft_interp::FactReport, String> {
    match run_main_with_facts(c, &opts(), edit) {
        Ok(o) => Ok(o.fact_oracle.expect("a fact oracle report")),
        Err(e) => Err(e.message),
    }
}

/// The nodes of `f` whose kind and label `want` accepts.
fn nodes_where(f: &FnFacts, want: impl Fn(&str, &str) -> bool) -> Vec<weft_facts::NodeId> {
    f.nodes
        .iter()
        .enumerate()
        .filter(|(_, n)| want(&n.kind, &n.label))
        .map(|(i, _)| weft_facts::NodeId(u32::try_from(i).unwrap()))
        .collect()
}

/// The `Post` nodes of each `handle` of `f`.
fn post_nodes(f: &FnFacts) -> Vec<weft_facts::NodeId> {
    nodes_where(f, |k, _| k == "handle post")
}

/// The nodes of each perform of operation `op` in `f`.
fn perform_nodes(f: &FnFacts, op: &str) -> Vec<weft_facts::NodeId> {
    nodes_where(f, |k, l| k.starts_with("perform") && l == op)
}

/// True if place `q` of `f` is `var` or below it.
fn of_var(f: &FnFacts, q: weft_facts::PlaceId, var: &str) -> bool {
    let d = &f.place(q).display;
    d == var || d.starts_with(&format!("{var}[")) || d.starts_with(&format!("{var}."))
}

/// Removes the reads of `var` at the nodes `ns` of `f`. Returns the removed
/// places.
fn drop_reads(f: &mut FnFacts, ns: &[weft_facts::NodeId], var: &str) -> Vec<weft_facts::PlaceId> {
    let drop: Vec<(weft_facts::NodeId, weft_facts::PlaceId)> = f
        .reads_at
        .iter()
        .filter(|&&(n, q)| ns.contains(&n) && of_var(f, q, var))
        .copied()
        .collect();
    f.reads_at.retain(|x| !drop.contains(x));
    drop.into_iter().map(|(_, q)| q).collect()
}

/// Removes the changes (`mutates_at` and `lends_mut`) of `var` at the
/// nodes `ns` of `f`. Returns the count of removed facts.
fn drop_changes(f: &mut FnFacts, ns: &[weft_facts::NodeId], var: &str) -> usize {
    let muts: Vec<(weft_facts::NodeId, weft_facts::PlaceId)> = f
        .mutates_at
        .iter()
        .filter(|&&(n, q)| ns.contains(&n) && of_var(f, q, var))
        .copied()
        .collect();
    let lends: Vec<(weft_facts::NodeId, weft_facts::PlaceId)> = f
        .lends_mut
        .iter()
        .filter(|&&(n, q)| ns.contains(&n) && of_var(f, q, var))
        .copied()
        .collect();
    f.mutates_at.retain(|x| !muts.contains(x));
    f.lends_mut.retain(|x| !lends.contains(x));
    muts.len() + lends.len()
}

/// The facts of `main` with no read of `v` at `Post` of each `handle`.
fn no_post_read_of_v(f: &mut FnFacts) {
    if f.name == "main" {
        let ns = post_nodes(f);
        assert!(
            !drop_reads(f, &ns, "v").is_empty(),
            "no read of `v` at `Post`"
        );
    }
}

/// The facts of `main` with no read of `v` at the perform nodes of `tick`.
fn no_perform_read_of_v(f: &mut FnFacts) {
    if f.name == "main" {
        let ns = perform_nodes(f, "tick");
        assert!(
            !drop_reads(f, &ns, "v").is_empty(),
            "no read of `v` at `tick`"
        );
    }
}

/// The run of probe `name` of `fixes/o96` passes with the facts of the
/// generator, and A3 checks it. Returns the report.
fn o96_passes(name: &str) -> weft_interp::FactReport {
    let c = checked(&probe("o96", name));
    let r = fo_run(&c, |_| {}).unwrap_or_else(|m| panic!("{name}: {m}"));
    assert!(r.summary > 0, "{name}: A3 checked nothing: {r:?}");
    r
}

/// The failure of A3 or D4 of a run of `c` with the facts that `edit`
/// changes.
fn fails(c: &Checked, edit: impl Fn(&mut FnFacts) + Sync) -> String {
    match fo_run(c, edit) {
        Ok(r) => panic!("the broken facts pass: {r:?}"),
        Err(m) => m,
    }
}

/// Form 1 (the program of issue #96): the clause resumes in a scope body
/// and reads `v` after the scope. The read runs after the rest of the
/// handled body, so A3 checks it with `Post`. Main checks it with the
/// perform node and fails. M1: with no read of `v` at `Post`, A3 fails and
/// names `handle post`. M2: with the read moved to the perform node (main
/// accepts these facts), A3 fails.
#[test]
fn a_clause_that_resumes_in_a_scope_body_names_its_later_code_at_post() {
    for name in [
        "s01_scope_post_read_once_ok",
        "s02_scope_post_read_multi_ok",
    ] {
        let r = o96_passes(name);
        assert!(r.site_flips > 0, "{name}: {r:?}");
        assert_eq!(r.site_flips_other, 0, "{name}: {r:?}");
        let c = checked(&probe("o96", name));
        // M1.
        let m = fails(&c, no_post_read_of_v);
        assert!(m.starts_with("summary oracle (A3)"), "{name}: {m}");
        assert!(m.contains("handle post"), "{name}: {m}");
        assert!(m.contains("read of `v`"), "{name}: {m}");
        // M2.
        let m = fails(&c, |f| {
            if f.name != "main" {
                return;
            }
            let post = post_nodes(f);
            let moved = drop_reads(f, &post, "v");
            assert!(!moved.is_empty());
            for n in perform_nodes(f, "tick") {
                for &q in &moved {
                    if !f.reads_at.contains(&(n, q)) {
                        f.reads_at.push((n, q));
                    }
                }
            }
        });
        assert!(m.starts_with("summary oracle (A3)"), "{name}: {m}");
        assert!(m.contains("handle post"), "{name}: {m}");
    }
}

/// Form 2: the clause runs a nested `handle` whose handled body does not
/// resume `tick`, then reads (`n01`) or changes (`n02`) `v`, then resumes.
/// That code runs before the resume point, so A3 checks it with the perform
/// node of `tick`. Main changes the site to `Post` when the clause frame
/// leaves the nested `handle`, and fails. M3: with no read of `v` at the
/// perform node, A3 fails and names the perform node. M4: with no change of
/// `v` there, A3 fails and names the perform node (main does not see M4).
#[test]
fn a_clause_with_a_handle_before_its_resume_names_its_code_at_the_perform_node() {
    let c = checked(&probe("o96", "n01_handle_before_read_ok"));
    o96_passes("n01_handle_before_read_ok");
    // M3.
    let m = fails(&c, no_perform_read_of_v);
    assert!(m.starts_with("summary oracle (A3)"), "{m}");
    assert!(m.contains("`tick` (perform"), "{m}");
    assert!(!m.contains("handle post"), "{m}");
    let c = checked(&probe("o96", "n02_handle_before_write_ok"));
    o96_passes("n02_handle_before_write_ok");
    // M4.
    let m = fails(&c, |f| {
        if f.name == "main" {
            let ns = perform_nodes(f, "tick");
            assert!(drop_changes(f, &ns, "v") > 0, "no change of `v` at `tick`");
        }
    });
    assert!(m.starts_with("summary oracle (A3)"), "{m}");
    assert!(m.contains("`tick` (perform"), "{m}");
    assert!(m.contains("write of `v`"), "{m}");
}

/// M8 (plan stage R0z Z4 Part B, `fixes/r0z4pb/a22_branch_ok`): the handled
/// body of a nested handler does not resume (`ask(false)`), so the clause
/// reads `v` before any resume point, at the perform node. With no read of
/// `v` there, A3 fails. Main looks at `Post` after the nested `handle` and
/// does not see M8.
#[test]
fn a_handled_body_that_does_not_resume_keeps_the_clause_before_its_resume() {
    let c = checked(&probe("r0z4pb", "a22_branch_ok"));
    let r = fo_run(&c, |_| {}).unwrap_or_else(|m| panic!("{m}"));
    assert!(r.summary > 0, "{r:?}");
    let m = fails(&c, |f| {
        if f.name == "main" {
            let ns = perform_nodes(f, "ask");
            assert!(
                !drop_reads(f, &ns, "v").is_empty(),
                "no read of `v` at `ask`"
            );
        }
    });
    assert!(m.starts_with("summary oracle (A3)"), "{m}");
    assert!(m.contains("`ask` (perform"), "{m}");
}

/// The direct form of stage F14: the clause frame itself resumes.
const DIRECT: &str = "effect Tick { fn tick(x: &u64) }
        fn main() {
 let v: Vec<u64> = Vec.new()
 v.push(1)
 let out: Vec<&u64> = Vec.new()
        handle Tick { fn tick(x) { out.push(x)
 resume(())
 print(v.len())
 print(out[0]) } } in { tick(&v[0])
 print(v.len()) }
        print(out.len())
}
";

/// The forms that the fix does not change keep their checks (pins; main
/// fails each mutation too). M5: the direct form with no read of `v` at
/// `Post`. M6: a resume in a handled body of the clause (plan stage R0z Z4
/// Part B, `fixes/r0z4pb/a01b_post_read_ok`) with no read of `v` at `Post`.
/// M7: a resume in the block of `with_timeout` (plan stage R0z Z4b,
/// `fixes/r0z4b/p01_post_part_ok`, the clause clears `w` after the block)
/// with no change of `w` at `Post`. Each fails A3 at `handle post`.
#[test]
fn the_direct_handled_and_runtime_resumes_check_their_later_code_at_post() {
    let cases = [
        (checked(DIRECT), "v", true),
        (checked(&probe("r0z4pb", "a01b_post_read_ok")), "v", true),
        (checked(&probe("r0z4b", "p01_post_part_ok")), "w", false),
    ];
    for (c, var, read) in &cases {
        let r = fo_run(c, |_| {}).unwrap_or_else(|m| panic!("{m}"));
        assert!(r.summary > 0, "{r:?}");
        assert!(r.site_flips > 0, "{r:?}");
        assert_eq!(r.site_flips_other, 0, "{r:?}");
        let m = fails(c, |f| {
            if f.name != "main" {
                return;
            }
            let ns = post_nodes(f);
            if *read {
                assert!(!drop_reads(f, &ns, var).is_empty(), "no read at `Post`");
            } else {
                assert!(drop_changes(f, &ns, var) > 0, "no change at `Post`");
            }
        });
        assert!(m.starts_with("summary oracle (A3)"), "{m}");
        assert!(m.contains("handle post"), "{m}");
    }
}

/// D4, form 1 (`a01_scope_post_abort_ok`, `a03_scope_abort_after_resume_ok`):
/// the clause resumes in a scope body, then an abort unwinds the frame of
/// the handled body of Stop, which holds a linear value. That frame waits
/// at the `handle` of Tick, so D4 checks it with the nodes of the clause
/// frame above it: `Post` after the resume event. M9: with no `may_abort` at
/// `Post`, D4 fails. Main checks with the perform node and does not see M9.
#[test]
fn an_abort_after_a_resume_in_a_scope_body_is_checked_at_post() {
    for name in ["a01_scope_post_abort_ok", "a03_scope_abort_after_resume_ok"] {
        let c = checked(&probe("o96", name));
        let r = fo_run(&c, |_| {}).unwrap_or_else(|m| panic!("{name}: {m}"));
        assert!(r.checks > 0, "{name}: {r:?}");
        let m = fails(&c, |f| {
            if f.name == "main" {
                let ns = post_nodes(f);
                let before = f.may_abort.len();
                f.may_abort.retain(|n| !ns.contains(n));
                assert!(f.may_abort.len() < before, "no `may_abort` at `Post`");
            }
        });
        assert!(m.starts_with("fact oracle (D4)"), "{name}: {m}");
        assert!(m.contains("handle post"), "{name}: {m}");
    }
}

/// D4, form 2 (`a02_handle_before_abort_ok`): the clause runs a nested
/// `handle` that does not resume `tick`, then an abort unwinds the frame
/// with the linear value. D4 checks it with the perform node of `tick`. M10:
/// with no `may_abort` at that node, D4 fails and names it.
#[test]
fn an_abort_before_the_resume_of_a_clause_is_checked_at_the_perform_node() {
    let c = checked(&probe("o96", "a02_handle_before_abort_ok"));
    let r = fo_run(&c, |_| {}).unwrap_or_else(|m| panic!("{m}"));
    assert!(r.checks > 0, "{r:?}");
    let m = fails(&c, |f| {
        if f.name == "main" {
            let ns = perform_nodes(f, "tick");
            let before = f.may_abort.len();
            f.may_abort.retain(|n| !ns.contains(n));
            assert!(f.may_abort.len() < before, "no `may_abort` at `tick`");
        }
    });
    assert!(m.starts_with("fact oracle (D4)"), "{m}");
    assert!(m.contains("`tick` (perform"), "{m}");
}

/// `FactOracle::enter` (`s08_scope_post_perform_ok`): after a resume in a
/// scope body, the clause performs `log` of an outer handler. The clause of
/// Log starts with the site of the clause of Tick: `Post` of its `handle`.
/// M11: with no read of `v` at `Post`, the read of `v` by the clause of Log
/// fails A3 at `handle post`.
#[test]
fn a_clause_that_a_clause_starts_after_its_resume_event_names_its_code_at_post() {
    o96_passes("s08_scope_post_perform_ok");
    let c = checked(&probe("o96", "s08_scope_post_perform_ok"));
    let m = fails(&c, no_post_read_of_v);
    assert!(m.starts_with("summary oracle (A3)"), "{m}");
    assert!(m.contains("handle post"), "{m}");
    assert!(m.contains("read of `v`"), "{m}");
}

/// A clause frame with no known site at its start (`s14_light_performer_ok`:
/// a scope body of the handled body performs `tick`, and the oracle does not
/// follow that frame). After the resume event the site is `Post`, so A3
/// checks the code after the scope. M12: with no read of `v` at `Post`, A3
/// fails. Main never changes the site there and checks nothing.
#[test]
fn a_clause_with_no_known_site_is_checked_at_post_after_its_resume_event() {
    o96_passes("s14_light_performer_ok");
    let c = checked(&probe("o96", "s14_light_performer_ok"));
    let m = fails(&c, no_post_read_of_v);
    assert!(m.starts_with("summary oracle (A3)"), "{m}");
    assert!(m.contains("handle post"), "{m}");
}

/// Form 1 with a write (the probe `s03_scope_post_write_once_ok` of the
/// design of O96; it waits for a `lost-clean` signature before it goes into
/// tier 1, because the old pipeline gives a false W0301): the clause clears
/// `v` after a scope body that resumes a `once` continuation. The rest ended,
/// so the clear is at `Post`. M13: with no change of `v` at `Post`, A3 fails
/// and names `handle post`. Main fails A3 at the perform node with the facts
/// of the generator.
const SCOPE_POST_WRITE: &str = "effect Tick { fn tick() }
fn main() {
    let v: Vec<u64> = Vec.new()
    v.push(1)
    handle Tick { fn tick() {
            scope { s =>
                resume(())
            }
            v.clear()
            print(v.len())
        } } in {
        let r = &v[0]
        tick()
        print(r + 1)
    }
}
";

#[test]
fn a_clause_that_changes_a_place_after_a_resume_in_a_scope_body_is_checked_at_post() {
    let c = checked(SCOPE_POST_WRITE);
    let r = fo_run(&c, |_| {}).unwrap_or_else(|m| panic!("{m}"));
    assert!(r.summary > 0, "{r:?}");
    assert!(r.site_flips > 0, "{r:?}");
    let m = fails(&c, |f| {
        if f.name == "main" {
            let ns = post_nodes(f);
            assert!(drop_changes(f, &ns, "v") > 0, "no change of `v` at `Post`");
        }
    });
    assert!(m.starts_with("summary oracle (A3)"), "{m}");
    assert!(m.contains("handle post"), "{m}");
    assert!(m.contains("write of `v`"), "{m}");
}

// Issue #97 (stage O97, part 1): the clause oracle A5 and a second run of
// the function of a handler. Cause A: A5 walks only the frames of the run of
// the handler (the run line of each frame, and a frame whose body starts a
// run ends the walk, as a callee of another unit does). Cause C: a node with
// another capability of the handler, or a perform of a closure body through a
// captured capability that runs the clause, is not a failure of the escape
// check, but it does not give `ran`. Cause B (a function value that a callee
// runs) is a gap of the facts: A5 keeps that failure.

/// The nodes of `f` of kind `call` whose label is `callee`.
fn call_nodes(f: &FnFacts, callee: &str) -> Vec<weft_facts::NodeId> {
    nodes_where(f, |k, l| k == "call" && l == callee)
}

/// Removes each `performs_at` fact of `f` at the nodes `ns`. Returns the
/// count.
fn drop_performs(f: &mut FnFacts, ns: &[weft_facts::NodeId]) -> usize {
    let before = f.performs_at.len();
    f.performs_at.retain(|(n, _)| !ns.contains(n));
    before - f.performs_at.len()
}

/// The clean probes of `fixes/o97` pass the fact oracle, and A5 checks them.
/// On main 15 of them fail A5 or the task start check.
#[test]
fn the_clauses_of_an_outer_run_pass_the_clause_cover() {
    let dir =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes/o97");
    let mut names: Vec<String> = std::fs::read_dir(&dir)
        .unwrap()
        .filter_map(|e| {
            let n = e.unwrap().file_name().into_string().unwrap();
            n.strip_suffix("_ok.wf").map(|x| format!("{x}_ok"))
        })
        .collect();
    names.sort();
    assert!(names.len() >= 20, "{names:?}");
    for name in names {
        let c = checked(&probe("o97", &name));
        let r = fo_run(&c, |_| {}).unwrap_or_else(|m| panic!("{name}: {m}"));
        assert!(r.clause > 0, "{name}: A5 checked nothing: {r:?}");
    }
}

/// Cause A, the mutation of the outer call node (`a01_direct_n2_ok`, the
/// program of issue #97): the clause of the outer run runs from the call
/// `run(n - 1)`. With no `performs_at` there, A5 fails and names that call,
/// not the perform of the clause of the inner run (main names that one).
#[test]
fn a_clause_of_an_outer_run_is_checked_at_its_call_node() {
    let c = checked(&probe("o97", "a01_direct_n2_ok"));
    let m = fails(&c, |f| {
        if f.name == "run" {
            let ns = call_nodes(f, "run");
            assert!(drop_performs(f, &ns) > 0, "no `performs_at` at `run`");
        }
    });
    assert!(m.starts_with("clause oracle (A5)"), "{m}");
    assert!(m.contains("`run` (call"), "{m}");
}

/// Cause A, two activations (`a08_cap_down_ok`): the outer run gives
/// `|| tick()` to the inner run. Only the call node `run` of the outer run
/// has `performs_at`. With it removed, A5 fails with "no node of the frames".
/// Main walks the frames of the inner run and finds `performs_at` at the
/// node that runs `f()` there, so main passes these broken facts.
#[test]
fn a_node_of_another_run_does_not_run_the_clause_of_the_outer_run() {
    let c = checked(&probe("o97", "a08_cap_down_ok"));
    let m = fails(&c, |f| {
        if f.name == "run" {
            let ns = call_nodes(f, "run");
            assert!(drop_performs(f, &ns) > 0, "no `performs_at` at `run`");
        }
    });
    assert!(m.starts_with("clause oracle (A5)"), "{m}");
    assert!(m.contains("no node of the frames"), "{m}");
}

/// A sibling closure (`a11_sibling_closure_ok`): the `handle` is in a
/// closure body `c`, and the closure `s` that `outer` made runs `|| tick()` in
/// the handled body. A5 checks no frame above `s` (it is outside the run of
/// `c`). The only `performs_at` of `outer` is at the run node `s(...)` of
/// the handled body. With it removed, A5 still fails.
#[test]
fn a_sibling_closure_ends_the_walk_and_its_run_node_must_run_the_clause() {
    let c = checked(&probe("o97", "a11_sibling_closure_ok"));
    let m = fails(&c, |f| {
        if f.name == "outer" {
            assert_eq!(f.performs_at.len(), 1, "{:?}", f.performs_at);
            f.performs_at.clear();
        }
    });
    assert!(m.starts_with("clause oracle (A5)"), "{m}");
}

/// HENV-SHADOW in one unit (`c05_henv_same_unit_ok`): a closure of the
/// handled body of H runs in the handled body of an inner H2 of the same
/// effect. Only the run node `c()` has `performs_at` with the capability of
/// H. With it removed, A5 fails: a perform of a closure body through a
/// captured capability (`cap_runs`) does not give `ran`.
#[test]
fn a_perform_through_a_captured_capability_does_not_run_the_clause_alone() {
    let c = checked(&probe("o97", "c05_henv_same_unit_ok"));
    let m = fails(&c, |f| {
        if f.name == "outer" {
            let ns = call_nodes(f, "c");
            assert!(drop_performs(f, &ns) > 0, "no `performs_at` at `c`");
        }
    });
    assert!(m.starts_with("clause oracle (A5)"), "{m}");
    assert!(m.contains("no node of the frames"), "{m}");
}

/// The clause does not forward, and a closure performs `tick` through its
/// captured capability (`fwd2_nofwd` of the design).
const NO_FORWARD_PERFORM: &str = "effect Tick { fn tick() }
fn outer() {
    let v = Vec.new()
    v.push(1)
    handle Tick { fn tick() {
            resume(())
            let z = v.len()
        } } in {
        let c = || tick()
        c()
    }
}
fn main() { handle Tick { fn tick() { resume(()) } } in { outer() } }
";

/// The clause does not forward, and a closure calls a function with `tick`
/// in its row: the facts give the closure node another capability of the
/// handler (a non-forwarding `fwd1` of the design).
const NO_FORWARD_CALL: &str = "effect Tick { fn tick() }
fn work() { tick() }
fn outer() {
    let v = Vec.new()
    v.push(1)
    handle Tick { fn tick() {
            resume(())
            let z = v.len()
        } } in {
        let c = || work()
        c()
    }
}
fn main() { handle Tick { fn tick() { resume(()) } } in { outer() } }
";

/// The run node `c()` must have `performs_at` with the capability of the
/// table of `outer`, also when the closure node has `cap_runs` or another
/// capability of the handler: with it removed, A5 fails (HENV-SHADOW), as on
/// main.
#[test]
fn the_run_node_of_a_closure_must_run_the_clause() {
    for src in [NO_FORWARD_PERFORM, NO_FORWARD_CALL] {
        let c = checked(src);
        let r = fo_run(&c, |_| {}).unwrap_or_else(|m| panic!("{m}"));
        assert!(r.clause > 0, "{r:?}");
        let m = fails(&c, |f| {
            if f.name == "outer" {
                let ns = call_nodes(f, "c");
                assert!(drop_performs(f, &ns) > 0, "no `performs_at` at `c`");
            }
        });
        assert!(m.starts_with("clause oracle (A5)"), "{m}");
        assert!(m.contains("no node of the frames"), "{m}");
    }
}

/// Cause C (`c01_fwd_closure_perform_ok`): the closure node performs `tick`
/// through its captured capability, and the clause forwards. The node is in
/// `cap_runs`, so it is not a failure of the escape check. With the mutation
/// `no_cap_runs` the oracle fails at the closure node, as main does.
#[test]
fn a_closure_that_performs_through_its_capture_runs_the_clause() {
    let c = checked(&probe("o97", "c01_fwd_closure_perform_ok"));
    let r = fo_run(&c, |_| {}).unwrap_or_else(|m| panic!("{m}"));
    assert!(r.clause_covered > 0, "{r:?}");
    let o = RunOptions {
        no_cap_runs: true,
        ..opts()
    };
    let m = match run_main_with_facts(&c, &o, |_| {}) {
        Ok(_) => panic!("the run with no `cap_runs` passes"),
        Err(e) => e.message,
    };
    assert!(m.starts_with("clause oracle (A5)"), "{m}");
    assert!(m.contains("`tick` (perform"), "{m}");
    assert!(m.contains("escapes_at"), "{m}");
}

/// Cause C (`c03_closure_calls_ok`): a closure of the handled body calls
/// `run(n - 1)`; the facts give that node the capability of the table of the
/// closure body (and `cap_runs`). With the mutation `no_cap_runs` the other
/// capability alone covers the node; with those facts removed too, A5 fails
/// at the closure node.
#[test]
fn a_closure_node_with_another_capability_of_the_handler_is_covered() {
    let c = checked(&probe("o97", "c03_closure_calls_ok"));
    let o = RunOptions {
        no_cap_runs: true,
        ..opts()
    };
    let r = match run_main_with_facts(&c, &o, |_| {}) {
        Ok(x) => x.fact_oracle.expect("a fact oracle report"),
        Err(e) => panic!("{}", e.message),
    };
    assert!(r.clause_covered > 0, "{r:?}");
    let broken = run_main_with_facts(&c, &o, |f| {
        if f.name != "run" {
            return;
        }
        // The capability of the table of `run` is the one at the perform of
        // `tick` in the handled body; the closure node has another one.
        let ticks = perform_nodes(f, "tick");
        let main_cap: Vec<weft_facts::CapId> = f
            .performs_at
            .iter()
            .filter(|(n, _)| ticks.contains(n))
            .map(|&(_, k)| k)
            .collect();
        let before = f.performs_at.len();
        f.performs_at.retain(|(_, k)| main_cap.contains(k));
        assert!(f.performs_at.len() < before, "no other capability");
    });
    let m = match broken {
        Ok(_) => panic!("the broken facts pass"),
        Err(e) => e.message,
    };
    assert!(m.starts_with("clause oracle (A5)"), "{m}");
    assert!(m.contains("`run` (call"), "{m}");
}

/// Cause B passes after stage O97B (part 2, the value destinations): a
/// callee runs a function item with `tick` in its row, and the facts send the
/// effect to the local handler at the call `apply` (before the stage they sent
/// it past the function, and A5 failed at `apply`).
#[test]
fn a_function_value_that_a_callee_runs_passes_the_clause_cover() {
    let recursive = "effect Tick { fn tick() }
fn run(n: u64) {
    let u = Vec.new()
    u.push(7)
    let v = Vec.new()
    v.push(1)
    let keep = &u[0]
    handle Tick { fn tick() {
            if n > 0 { tick() }
            resume(())
            let z = v.len()
        } } in {
        if n > 0 { apply(run, n - 1) }
        tick()
        keep = &v[0]
    }
    print(keep + 1)
}
fn main() {
    handle Tick { fn tick() { resume(()) } } in { run(2) }
}
fn apply(f: fn(u64), n: u64) { f(n) }
";
    let plain = "effect Tick { fn tick() }
fn work(n: u64) { tick() }
fn outer() {
    let v = Vec.new()
    v.push(1)
    handle Tick { fn tick() {
            let z = v.len()
            resume(())
        } } in {
        let r = &v[0]
        apply(work, 1)
        print(r + 0)
    }
}
fn main() { handle Tick { fn tick() { resume(()) } } in { outer() } }
fn apply(f: fn(u64), n: u64) { f(n) }
";
    for src in [recursive, plain] {
        let c = checked(src);
        if let Err(m) = fo_run(&c, |_| {}) {
            panic!("cause B fails: {m}");
        }
    }
}

/// A handled body or a clause moves a part out of a local of the function
/// that waits at the `handle` (`carrier_values.rs` found it): the facts have
/// the move (`moved_part`) and no change of the part. With no `moved_part`,
/// the oracle must fail.
#[test]
fn a_part_that_a_body_moves_out_passes_the_summary_oracle() {
    let body = "effect N { fn n() }
fn main() {
    let v = [[1]]
    let y = [2]
    handle N { fn n() { print(2) } } in { y = v[0]; n() }
    print(y[0])
}
";
    let clause = "effect N { fn n() }
fn n2() / N { n() }
fn main() {
    let v = [[1]]
    let y = [2]
    handle N { fn n() { resume(()); y = v[0] } } in { n2() }
    print(y[0])
}
";
    for src in [body, clause] {
        let c = checked(src);
        if let Err(m) = fo_run(&c, |_| {}) {
            panic!("the oracle fails: {m}");
        }
        let m = fo_run(&c, |f| f.moved_part.clear()).expect_err("a missing move passes");
        assert!(m.contains("of `v[]`"), "{m}");
    }
}

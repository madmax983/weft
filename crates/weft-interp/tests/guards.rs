//! Run-time guards. The checker rejects these programs; the interpreter runs the
//! unchecked analysis and must stop with a clear error.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, missing_docs)]

use weft_interp::{run_analysis_main, run_analysis_tests, ErrorKind, RunOptions, RunOutcome};
use weft_sema::Options;

fn opts() -> RunOptions {
    RunOptions {
        max_steps: Some(100_000),
        ..RunOptions::default()
    }
}

fn run(src: &str) -> Result<RunOutcome, weft_interp::RuntimeError> {
    let a = weft_sema::analyze_source(src, Options::default()).unwrap();
    run_analysis_main(&a, &opts())
}

/// A program with a type error has no IR, so it does not run (plan stage
/// R4 removed the AST engine, which ran it). The checker rejects it.
fn no_ir(src: &str) {
    match run(src) {
        Ok(o) => panic!("expected no IR, but the program ran: {}", o.stdout),
        Err(e) => {
            assert_eq!(e.kind, ErrorKind::NoIr, "{}", e.message);
            assert!(
                e.message.starts_with("the program has no IR: ")
                    && e.message.contains("a type error"),
                "{}",
                e.message
            );
        }
    }
}

fn fault(src: &str, want: &str) {
    match run(src) {
        Ok(o) => panic!("expected `{want}`, but the program ran: {}", o.stdout),
        Err(e) => assert!(
            e.message.contains(want),
            "expected `{want}`, found `{}`",
            e.message
        ),
    }
}

#[test]
fn guards_on_values() {
    fault(
        "fn main() { let v = Vec.new()\n let w = v\n print(v.len()) }",
        "a `Vec` is needed here",
    );
    fault("fn main() { print(1.s - 2.s) }", "duration underflow");
    fault(
        "fn main() { let x = 9223372036854775807\n print(x * 2) }",
        "integer overflow",
    );
    fault("fn main() { let z = 0\n print(5 % z) }", "division by zero");
    fault(
        "fn main() { print(2 - 3 + -9223372036854775807 - 9) }",
        "overflow",
    );
}

#[test]
fn a_program_with_a_type_error_does_not_run() {
    for src in [
        "fn main() { let n = 5\n n(1) }",
        "struct P { x: u64 }\nfn main() { let p = P { x: 1 }\n print(p.y) }",
        "fn main() { let n = 5\n n.foo() }",
        "fn main() { let n = 5\n print(n[0]) }",
        "fn main() { print(1 + true) }",
        "fn main() { if 1 { print(1) } }",
        "fn main() { print(-true) }",
        "fn main() { print(!5) }",
        "fn main() { let v = [1]\n print(v[-1]) }",
        // A field of a literal, other than the duration units `s` and `ms`.
        "fn main() / clock { sleep(1.sleep) }",
        "fn main() { print(2.s, 500.x) }",
        "fn main() { print(18446744073709551615) }",
        "fn main() { for x in 5 { print(x) } }",
        "fn main() { let (a, b) = (1, 2, 3) }",
        "struct S { x: u64 }\nfn main() { let S(a) = 5 }",
        "fn main() { print(nope) }",
        "fn main() { nope(1) }",
    ] {
        no_ir(src);
    }
}

#[test]
fn guards_allow_valid_unusual_forms() {
    let o = run(
        "mod m { pub struct S { x: u64 }\n pub fn f() -> u64 { 7 } }\nenum E { A(u64), B }\n\
         fn main(env: Env) / io {\n print(m.S(1), E.A(2), E.B, m.f)\n let g = m.f\n print(g())\n\
         print(env.fs, env.stdout, env.net.listen(\":1\"))\n\
         scope { s =>\n let t = s.spawn(|| 1)\n print(t, s)\n t.join()\n }\n\
         handle Log { fn info(m) { print(resume)\n resume(()) } } in log.info(\"x\")\n\
         let x = 0\n let x = x + 1\n print(x)\n let y\n y = 4\n print(y)\n}",
    )
    .unwrap();
    assert_eq!(
        o.stdout,
        "S { x: 1 } A(2) B <fn m.f>\n7\n<FsCap> <Stdout> <Listener>\n<task 1> <scope>\n<continuation>\n1\n4\n"
    );
}

#[test]
fn unwinding_finds_nested_linear_values_innermost_first() {
    // Values in a frame unwind from the newest local to the oldest; values inside
    // a Vec, a Box, a tuple or a struct field are found too.
    let src = "linear struct Tx { id: u64 }\n on abort = undo\n\
        struct Holder { tx: Tx, n: u64 }\n\
        fn undo(t: Tx) { let Tx(id) = t\n print(\"undo {id}\") }\n\
        fn work() / fail {\n let txs = Vec.new()\n txs.push(Tx { id: 1 })\n txs.push(Tx { id: 2 })\n\
         let h = Holder { tx: Tx { id: 3 }, n: 0 }\n let b = Box.new(Tx { id: 4 })\n\
         let pair = (Tx { id: 5 }, 1)\n let e = Some(Tx { id: 7 })\n fail(\"stop\")\n }\n\
        fn main() { handle Fail { fn fail(m) { print(\"caught {m}\") } } in work() }";
    let o = run(src).unwrap();
    assert_eq!(
        o.stdout,
        "caught stop\nundo 7\nundo 5\nundo 4\nundo 3\nundo 1\nundo 2\n"
    );
}

/// The checker rejects a linear value with no `on abort` across an abort
/// (W0602). The unwinder cannot finish such a value, so it stops.
#[test]
fn unwinding_a_linear_value_with_no_on_abort_is_a_fault() {
    let src = "linear struct Bare { id: u64 }\n\
        fn work() / fail {\n let bare = Bare { id: 6 }\n fail(\"stop\")\n }\n\
        fn main() { handle Fail { fn fail(m) { print(\"caught {m}\") } } in work() }";
    fault(src, "a linear value of type `Bare` has no `on abort`");
}

/// Each copy of the frames of a `multi` continuation has the same linear
/// record. When one copy aborts, `on abort` finishes the value. A later
/// consume in another copy is a fault.
#[test]
fn consuming_an_aborted_linear_value_is_a_fault() {
    let src = "effect Choice { multi fn choose() -> bool }\n\
        effect Stop { fn stop() }\n\
        linear struct Tx { id: u64 }\n on abort = undo\n\
        fn undo(t: Tx) { let Tx(i) = t\n print(\"undo {i}\") }\n\
        fn finish(t: Tx) { let Tx(i) = t\n print(\"finish {i}\") }\n\
        fn work() / Choice, Stop {\n let t = Tx { id: 1 }\n if choose() { stop() }\n finish(t)\n }\n\
        fn main() {\n handle Choice { fn choose() { resume(true); resume(false) } } in {\n\
         handle Stop { fn stop() { print(\"stopped\") } } in work()\n }\n }";
    fault(
        src,
        "a linear value was consumed after `on abort` finished it",
    );
}

#[test]
fn deadlock_is_detected() {
    // A task that waits for itself can never wake.
    let src =
        "fn main() / io {\n scope { s =>\n let t = s.spawn(|| 1)\n let u = t\n t.join()\n }\n}";
    let e = run(src).unwrap_err();
    assert!(
        e.message.contains("moved") || e.kind == ErrorKind::Deadlock,
        "{e}"
    );
}

#[test]
fn unchecked_tests_with_a_type_error_do_not_run() {
    let a = weft_sema::analyze_source(
        "test \"t\" { print(nope) }\ntest \"u\" { print(1) }",
        Options::default(),
    )
    .unwrap();
    let e = run_analysis_tests(&a, &opts()).expect_err("no IR");
    assert_eq!(e.kind, ErrorKind::NoIr, "{}", e.message);
    let a = weft_sema::analyze_source(
        "test \"t\" { assert(1 == 2) }\ntest \"u\" { print(1) }",
        Options::default(),
    )
    .unwrap();
    let ts = run_analysis_tests(&a, &opts()).unwrap();
    assert!(!ts[0].passed);
    assert!(ts[1].passed);
}

#[test]
fn a_closure_takes_a_moved_capture_when_it_is_made() {
    // The checker reports W0302 at `v.push(2)`: the closure has the value of
    // `v`, also if it never runs.
    fault(
        "fn take(v: Vec<u64>) -> usize { v.len() }\n\
         fn main() {\n let v = Vec.new()\n v.push(1)\n let f = || print(take(v))\n \
         v.push(2)\n print(v.len())\n}",
        "a `Vec` is needed here",
    );
    // A closure that only reads `v` reads its cell when it runs.
    let o = run(
        "fn main() {\n let v = Vec.new()\n let f = || print(v.len())\n \
         v.push(2)\n f()\n}",
    )
    .unwrap();
    assert_eq!(o.stdout, "1\n");
}

#[test]
fn a_multi_continuation_cannot_resume_after_its_clause_ends() {
    // The clause gives a closure that resumes to the body, which returns it.
    // The clause has ended when `main` calls it (W0313 in the checker).
    fault(
        "effect Ask { multi fn ask() -> fn() -> u64 }
         fn make() -> (fn() -> u64, u64) {
             handle Ask {
                 fn ask() {
                     let k = || { let (h, s) = resume(|| 7); h() + s }
                     resume(k)
                 }
             } in {
                 let f = ask()
                 (f, 1)
             }
         }
         fn main() { let (g, s) = make()\n print(g()) }",
        "resumed after it was dropped",
    );
}

/// The clause of a `once` operation performs a `multi` operation before it
/// resumes. So the frames of the `multi` continuation hold the clause frame
/// with a fresh `once` continuation (E5, the checker rejects it). A resume
/// of the `multi` continuation copies the frames. The verified fork of the
/// record (`Continuation::fork_multi`) refuses the fresh `once` record, so
/// two copies cannot both resume it.
#[test]
fn a_copy_of_a_fresh_once_continuation_is_a_fault() {
    fault(
        "effect Choice { multi fn choose() -> bool }
         effect Ask { fn ask() -> u64 }
         fn body() -> u64 / Ask { ask() + 1 }
         fn run() -> u64 / Choice {
             handle Ask {
                 fn ask() {
                     let b = choose()
                     if b { resume(1) } else { resume(2) }
                 }
             } in body()
         }
         fn main() {
             handle Choice { fn choose() { resume(true); resume(false) } } in print(run())
         }",
        "a copy of a `multi` continuation holds a fresh `once` continuation",
    );
}

/// Runs `src` with the oracle checks, and with the stock machine.
fn oracle_run(src: &str) -> (Result<RunOutcome, weft_interp::RuntimeError>, bool) {
    let a = weft_sema::analyze_source(src, Options::default()).unwrap();
    let stock = opts();
    let stock = run_analysis_main(&a, &stock).is_ok();
    let strict = RunOptions {
        oracle: true,
        ..opts()
    };
    (run_analysis_main(&a, &strict), stock)
}

#[test]
fn the_oracle_reports_what_the_stock_machine_lets_pass() {
    // Each program is wrong by the design, and the checker rejects it. The
    // stock machine runs it to the end; the oracle checks stop it (OR11).
    let cases = [
        (
            "fn main() { let v = Vec.new()\n v.push(1)\n let r = &v[0]\n v.clear()\n print(r) }",
            "a read of a freed cell",
        ),
        (
            "fn main() { let r = &0\n {\n let x = 5\n r = &x\n }\n print(r) }",
            "a local whose scope ended",
        ),
        (
            "fn main() { let v = Vec.new()\n v.push(1)\n let r = &v[0]\n v.push(2)\n print(r) }",
            "a read of a freed cell",
        ),
        (
            "linear struct Tx { id: u64 }\nfn main() { let t = Tx { id: 1 } }",
            "linear leak",
        ),
        (
            "fn main() / async { let n = 0\n scope { s =>\n s.spawn(|| n += 1)\n s.spawn(|| n += 2)\n }\n print(n) }",
            "data race",
        ),
        (
            // The closure holds the linear value, and nothing runs or drops it.
            "linear struct Tx { id: u64 }\nfn main() { let t = Tx { id: 1 }\n let f = || { let Tx(i) = t } }",
            "still live at the end of the run",
        ),
        // A read through a reference in an operand, and in a callee, is a
        // read for the race detector (O3-13).
        (
            "fn main() / async { let v = Vec.new()\n v.push(1)\n scope { s =>\n\
             s.spawn(|| { v[0] = 3 })\n let q = &v[0]\n print(q + 0)\n } }",
            "data race",
        ),
        (
            "fn show(r: &u64) { print(r + 0) }\n\
             fn main() / async { let n = 1\n scope { s =>\n s.spawn(|| { n = 5 })\n show(&n)\n } }",
            "data race",
        ),
        // A literal pattern reads the value that it tests, also through a
        // reference, and a destructure through a reference reads each part
        // that it copies (review of R3a).
        (
            "fn main() / async { let n = 1\n scope { s =>\n s.spawn(|| { n = 5 })\n\
             match n { 1 => print(0), _ => print(1) }\n } }",
            "data race",
        ),
        (
            "fn main() / async { let n = 1\n scope { s =>\n s.spawn(|| { n = 5 })\n\
             let q = &n\n match q { 1 => print(0), _ => print(1) }\n } }",
            "data race",
        ),
        // `print` of a moved value, and of a reference into a moved value.
        (
            "fn take_v(v: Vec<u64>) -> usize { v.len() }\n\
             fn main() { let v = Vec.new()\n v.push(1)\n print(take_v(v))\n print(v) }",
            "a moved value",
        ),
        (
            "struct P { a: u64, v: Vec<u64> }\n\
             fn main() { let p = P { a: 1, v: Vec.new() }\n let r = &p.a\n let q = p\n print(r)\n print(q.a) }",
            "a dangling reference",
        ),
        // A reference into a local of a frame that an abort path unwound
        // (F3-9).
        (
            "effect Keep { fn keep(r: &u64) }\n\
             fn deep() / Keep { let x = 5\n keep(&x) }\n\
             fn main() { let y = 1\n let last = &y\n\
             handle Keep { fn keep(r) { last = r } } in deep()\n print(last) }",
            "a local whose scope ended",
        ),
    ];
    for (src, want) in cases {
        let (strict, stock) = oracle_run(src);
        assert!(stock, "the stock machine fails: {src}");
        match strict {
            Ok(_) => panic!("expected `{want}`: {src}"),
            Err(e) => assert!(
                e.message.contains("oracle") && e.message.contains(want),
                "expected `{want}`, found `{}`",
                e.message
            ),
        }
    }
}

#[test]
fn the_oracle_accepts_correct_programs() {
    // A join, the end of a scope and a consume order the accesses and end
    // the linear value.
    let src = "linear struct Tx { id: u64 }\nfn done(t: Tx) { let Tx(i) = t }\n\
        fn main() / async { let n = 0\n let v = Vec.new()\n v.push(1)\n\
        scope { s => s.spawn(|| n += 1) }\n n += 1\n v.push(2)\n let r = &v[1]\n print(r)\n\
        let t = Tx { id: n }\n done(t)\n print(n) }";
    let (strict, stock) = oracle_run(src);
    assert!(stock);
    let out = strict.expect("the oracle accepts the program");
    assert_eq!(out.stdout, "2\n2\n");
}

#[test]
fn the_oracle_accepts_reads_after_a_join_and_an_unwound_frame() {
    // A read through a reference in an operand and in a callee after the
    // scope joined the task. A clause reads a local of the frame before the
    // abort path unwinds it. A moved value is printed through its new owner.
    let src = "effect Keep { fn keep(r: &u64) }\n\
        fn show(r: &u64) { print(r + 0) }\n\
        fn deep() / Keep { let x = 5\n keep(&x) }\n\
        fn main() / async { let v = Vec.new()\n v.push(1)\n\
        scope { s => s.spawn(|| { v[0] = 3 }) }\n let q = &v[0]\n print(q + 0)\n show(q)\n\
        handle Keep { fn keep(r) { print(r + 1) } } in deep()\n\
        let w = v\n print(w) }";
    let (strict, stock) = oracle_run(src);
    assert!(stock);
    let out = strict.expect("the oracle accepts the program");
    assert_eq!(out.stdout, "3\n3\n6\n[3]\n");
}

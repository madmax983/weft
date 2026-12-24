//! A differential test of the facts of clauses that move or bind a linear
//! value of the site (`factgen::handlers`, `kept_on_a_path` and `renew`).
//!
//! The test makes each program of a small set of shapes: the value before
//! the `handle` (live, `None`, moved), the body of each clause (a move, a
//! move and a new live value, a move and `None`, a move and a new value on
//! one branch, a new value with no move, no change, a read), how the
//! callee runs the clauses (one clause once, zero times or once, two times
//! in a row, in a loop; two clauses on two branches, or one after the
//! other; a callee that performs and then fails or stops, that performs
//! on one branch and then fails, or that fails
//! between two performs, also where a call of one or two levels makes the
//! first perform; a callee that performs three times in a row and then
//! fails or can fail before the third perform, also where a call of one or
//! two levels makes the first performs; the same where the first perform
//! can be of an operation that a handler outside the handler of the case
//! serves (`Tri`, `tres`), or where such a perform comes after the first
//! perform or on one branch, also with a clause of `tres` that does not
//! resume; a callee that
//! performs in a handled body, a clause, a scope or a block; a callee that
//! runs a function value that performs an operation), and what the
//! site does after the `handle`
//! (it consumes the value, it leaves it, or it reads a reference that it
//! took before the `handle` and then consumes the value). It checks each
//! program and runs `main` with `--unchecked --oracle` for each value of
//! the branch conditions. For some callees the clause changes the value
//! after its `resume` too. A callee that fails past the function also runs
//! with a value of a type with no `on abort` (`Raw`): the abort cannot
//! finish it. Each program where the oracle finds a fault must
//! have a checker error (soundness). The test prints the count of programs
//! that the checker rejects and that the oracle runs with no fault (false
//! positives): that count need not be 0.
//!
//! The test also makes the cases of `KEPT_BODIES`: the handled body itself
//! gives `t` a new value and moves it, with an abort point that a clause
//! stops (`kept_cases`). The cases of `MIXED` have two clauses of one
//! handler at one call node: one can end the call while the other aborts
//! past the function (`mixed_cases`), also next to a clause of a `multi`
//! operation that resumes two times (`multi_cases`), also where that clause
//! can fail past the function before its first `resume` (`MULTI_PRE`), or
//! fail to a local handler of `Fail` around the `handle`, with `t` outside
//! or inside that handler (`MULTI_LAND`).
//!
//! A second test runs the proof certificates of track P on each case
//! (`weft_check::proof::coverage`, as `weft check --proof-coverage` does).
//! A body with no proof whose function the checker accepts is in the
//! soundness gap. The count of these bodies must not grow (`GAP_BODIES`).
//! `CLAUSE_VALUES_GAP=1` prints each body of the gap with its reason.
//! `CLAUSE_VALUES_FP=1` prints each false positive with its kind.
//!
//! The two tests use the same outcomes (`outcomes`). The test checks each
//! program one time, with the library calls of `weft check` and `weft run`.
//! The run of `case(true, true)` and the proof coverage use that check.
//! The threads of the test take the cases one at a time, one thread for
//! each available core. The workspace builds the crates of the checker
//! and of the interpreter with optimization in the test profile
//! (`Cargo.toml`), else this test is too slow for CI.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::{check, check_text, faults, gap_of};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const HEAD: &str = "linear struct Tx { id: u64 }
    on abort = rollback
fn rollback(tx: Tx) { let Tx(i) = tx }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn eat(o: Option<Tx>) { match o { Some(x) => rollback(x), None => () } }
fn peek(o: &Option<Tx>) -> bool { match o { Some(x) => true, None => false } }
effect Ops { fn one(), fn two() }
fn work(c: bool) / Ops { if c { one() } else { two() } }
effect One { fn solo() }
fn work1() / One { solo() }
fn twice() / One { solo(); solo() }
fn looped() / One {
    let i = 0
    while i < 2 { solo(); i = i + 1 }
}
fn both() / Ops { one(); two() }
fn maybe(c: bool) / One { if c { solo() } }
effect Nop { fn nop() }
effect Stop { fn stop() }
fn once_fail() / One, fail { solo(); fail(\"x\") }
fn twice_fail() / One, fail { solo(); solo(); fail(\"x\") }
fn maybe_fail(c: bool) / One, fail { solo(); if c { fail(\"x\") } }
fn skip_fail(c: bool) / One, fail { if c { solo() }; fail(\"x\") }
fn both_fail() / Ops, fail { one(); two(); fail(\"x\") }
fn fail_first(c: bool) / One, fail { if c { fail(\"x\") }; solo() }
fn mid_fail(c: bool) / Ops, fail { one(); if c { fail(\"x\") }; two() }
fn seq2_fail() / Ops, fail { one(); two(); two(); fail(\"x\") }
fn seq2() / Ops { one(); two(); two() }
fn seq3_fail() / Ops, fail { one(); two(); one(); fail(\"x\") }
fn seq2_mid_fail(c: bool) / Ops, fail { one(); two(); if c { fail(\"x\") }; two() }
fn first_op() / Ops { one() }
fn first_op2() / Ops { first_op() }
fn call_mid(c: bool) / Ops, fail { first_op(); if c { fail(\"x\") }; two() }
fn call_mid2(c: bool) / Ops, fail { first_op2(); if c { fail(\"x\") }; two() }
fn both_call_fail() / Ops, fail { both(); fail(\"x\") }
fn seq2_call_fail() / Ops, fail { both(); two(); fail(\"x\") }
fn seq2_call2_fail() / Ops, fail { first_op2(); two(); two(); fail(\"x\") }
effect Tri { fn uno(), fn duo(), fn tres() }
fn tri2(c: bool) / Tri { if c { uno() } else { tres() }; duo(); duo() }
fn tri_fail(c: bool) / Tri, fail { if c { uno() } else { tres() }; duo(); duo(); fail(\"x\") }
fn tri_first(c: bool) / Tri { if c { uno() } else { tres() } }
fn tri_first2(c: bool) / Tri { tri_first(c) }
fn tri_call_fail(c: bool) / Tri, fail { tri_first(c); duo(); duo(); fail(\"x\") }
fn tri_call2_fail(c: bool) / Tri, fail { tri_first2(c); duo(); duo(); fail(\"x\") }
fn tri_one_fail(c: bool) / Tri, fail { if c { uno() } else { tres() }; fail(\"x\") }
fn tri_split(c: bool) / Tri { if c { uno(); tres() } else { uno(); duo() } }
fn tri_split_fail(c: bool) / Tri, fail { tri_split(c); fail(\"x\") }
fn tri_mid(c: bool) / Tri { uno(); if c { tres() }; duo() }
fn tri_last(c: bool) / Tri { uno(); duo(); if c { tres() } }
fn tri_mid_fail(c: bool) / Tri, fail { uno(); if c { tres() }; duo(); fail(\"x\") }
fn tri_twice(c: bool) / Tri { if c { tres() }; duo(); duo() }
fn twice_stop() / One, Stop { solo(); solo(); stop() }
fn in_handle() / One { handle Nop { fn nop() { resume(()) } } in { solo(); nop() } }
fn in_handle2() / One { handle Nop { fn nop() { resume(()) } } in { solo(); nop(); solo() } }
fn in_handle_stop(c: bool) / One {
    handle Nop { fn nop() { if c { resume(()) } } } in { nop(); solo() }
}
fn in_scope_stop(c: bool) / One, async {
    handle Nop { fn nop() { scope { s => if c { resume(()) } } } } in { nop(); solo() }
}
fn in_clause() / One { handle Nop { fn nop() { solo(); resume(()) } } in { nop() } }
fn in_scope() / One, async { scope { s => solo() } }
fn in_scope2() / One, async { scope { s => solo(); solo() } }
fn in_block(c: bool) / One { if c { { solo() } } else { { let k = 1; solo() } } }
fn in_both_handle() / Ops { handle Nop { fn nop() { resume(()) } } in { one(); nop(); two() } }
fn do_two() / Ops { two() }
fn run_two(f: fn()) / Ops { one(); f() }
linear struct Raw { id: u64 }
fn eat_raw(o: Option<Raw>) { match o { Some(x) => { let Raw(i) = x }, None => () } }
fn raw(n: u64) -> Raw { Raw { id: n } }
fn peek_raw(o: &Option<Raw>) -> bool { match o { Some(x) => true, None => false } }
fn fail_if(c: bool) / fail { if c { fail(\"x\") } }
fn stop_if(c: bool) / Stop { if c { stop() } }
";

/// The value of `t` before the `handle`.
const INITS: [(&str, &str); 3] = [
    ("live", "let t = Some(begin(1))"),
    ("none", "let t: Option<Tx> = None"),
    ("moved", "let t = Some(begin(1))\n    eat(t)"),
];

/// Gives the code of a case the type `Raw` in place of `Tx`: a linear type
/// with no `on abort`. An abort past the function cannot finish such a
/// value (W0602).
fn raw_text(code: &str) -> String {
    code.replace("eat(", "eat_raw(")
        .replace("begin(", "raw(")
        .replace("peek(", "peek_raw(")
        .replace("Option<Tx>", "Option<Raw>")
}

/// The body of a clause, before its `resume`.
const BODIES: [(&str, &str); 7] = [
    ("move", "eat(t)"),
    ("renew", "eat(t); t = Some(begin(2))"),
    ("empty", "eat(t); t = None"),
    ("branch", "eat(t); if d { t = Some(begin(2)) }"),
    ("over", "t = Some(begin(3))"),
    ("none", "print(0)"),
    ("read", "print(peek(&t))"),
];

/// How the handled code performs the operations: for one clause, once, two
/// times in a row, or in a loop; for two clauses, one of them on a branch,
/// or the two in a row. The callee can also perform and then not return (it
/// fails, or an outer clause does not resume), or perform in a body in its
/// body (a handled body, a clause, a scope), or perform one operation and
/// run a function value that performs the other. The last field is the frame of
/// the `handle`: `Wrap::Plain`, a local handler of `Fail` around it (its
/// clause can read `t`), a
/// `Fail` that leaves `case` (`main` handles it), a `Stop` handler around
/// it, a row with `async`, or a clause of `tres` with no resume (also
/// with the local handler of `Fail`).
const CALLEES: [(&str, usize, &str, Wrap); 73] = [
    ("", 1, "work1()", Wrap::Plain),
    ("maybe", 1, "maybe(c)", Wrap::Plain),
    ("twice", 1, "twice()", Wrap::Plain),
    ("loop", 1, "looped()", Wrap::Plain),
    ("", 2, "work(c)", Wrap::Plain),
    ("seq", 2, "both()", Wrap::Plain),
    ("oncefail", 1, "once_fail()", Wrap::FailIn),
    ("twicefail", 1, "twice_fail()", Wrap::FailIn),
    ("maybefail", 1, "maybe_fail(c)", Wrap::FailIn),
    ("maybefailout", 1, "maybe_fail(c)", Wrap::FailOut),
    ("skipfailout", 1, "skip_fail(c)", Wrap::FailOut),
    ("seqfail", 2, "both_fail()", Wrap::FailIn),
    ("oncefailout", 1, "once_fail()", Wrap::FailOut),
    ("twicefailout", 1, "twice_fail()", Wrap::FailOut),
    ("seqfailout", 2, "both_fail()", Wrap::FailOut),
    ("seqfailpeek", 2, "both_fail()", Wrap::FailPeek),
    ("midfail", 2, "mid_fail(c)", Wrap::FailIn),
    ("midfailout", 2, "mid_fail(c)", Wrap::FailOut),
    ("seq2fail", 2, "seq2_fail()", Wrap::FailIn),
    ("seq2failout", 2, "seq2_fail()", Wrap::FailOut),
    ("seq2failpeek", 2, "seq2_fail()", Wrap::FailPeek),
    ("seq2", 2, "seq2()", Wrap::Plain),
    ("seq3fail", 2, "seq3_fail()", Wrap::FailIn),
    ("seq3failout", 2, "seq3_fail()", Wrap::FailOut),
    ("seq2midfailout", 2, "seq2_mid_fail(c)", Wrap::FailOut),
    ("callmid", 2, "call_mid(c)", Wrap::FailIn),
    ("callmidout", 2, "call_mid(c)", Wrap::FailOut),
    ("callmid2", 2, "call_mid2(c)", Wrap::FailIn),
    ("callmid2out", 2, "call_mid2(c)", Wrap::FailOut),
    ("seqcallfail", 2, "both_call_fail()", Wrap::FailIn),
    ("seqcallfailout", 2, "both_call_fail()", Wrap::FailOut),
    ("seq2callfail", 2, "seq2_call_fail()", Wrap::FailIn),
    ("seq2callfailout", 2, "seq2_call_fail()", Wrap::FailOut),
    ("seq2call2failout", 2, "seq2_call2_fail()", Wrap::FailOut),
    ("tri2", 2, "tri2(c)", Wrap::Plain),
    ("trifail", 2, "tri_fail(c)", Wrap::FailIn),
    ("trifailout", 2, "tri_fail(c)", Wrap::FailOut),
    ("tricallfail", 2, "tri_call_fail(c)", Wrap::FailIn),
    ("tricallfailout", 2, "tri_call_fail(c)", Wrap::FailOut),
    ("tricall2fail", 2, "tri_call2_fail(c)", Wrap::FailIn),
    ("tricall2failout", 2, "tri_call2_fail(c)", Wrap::FailOut),
    ("trifailpeek", 2, "tri_fail(c)", Wrap::FailPeek),
    ("trionefail", 2, "tri_one_fail(c)", Wrap::FailIn),
    ("trionefailout", 2, "tri_one_fail(c)", Wrap::FailOut),
    ("trisplit", 2, "tri_split(c)", Wrap::Plain),
    ("trisplitfailout", 2, "tri_split_fail(c)", Wrap::FailOut),
    ("trimid", 2, "tri_mid(c)", Wrap::Plain),
    ("trilast", 2, "tri_last(c)", Wrap::Plain),
    ("trimidfail", 2, "tri_mid_fail(c)", Wrap::FailIn),
    ("trimidfailout", 2, "tri_mid_fail(c)", Wrap::FailOut),
    ("tritwice", 2, "tri_twice(c)", Wrap::Plain),
    ("tri2land", 2, "tri2(c)", Wrap::Land),
    ("trimidland", 2, "tri_mid(c)", Wrap::Land),
    ("trilastland", 2, "tri_last(c)", Wrap::Land),
    ("trisplitland", 2, "tri_split(c)", Wrap::Land),
    ("tritwiceland", 2, "tri_twice(c)", Wrap::Land),
    ("trifailland", 2, "tri_fail(c)", Wrap::LandFailIn),
    ("tricallfailland", 2, "tri_call_fail(c)", Wrap::LandFailIn),
    ("trimidfailland", 2, "tri_mid_fail(c)", Wrap::LandFailIn),
    ("failfirst", 1, "fail_first(c)", Wrap::FailIn),
    ("failfirstout", 1, "fail_first(c)", Wrap::FailOut),
    ("twicestop", 1, "twice_stop()", Wrap::Stop),
    ("inhandle", 1, "in_handle()", Wrap::Plain),
    ("inhandle2", 1, "in_handle2()", Wrap::Plain),
    ("inhandlestop", 1, "in_handle_stop(c)", Wrap::Plain),
    ("inscopestop", 1, "in_scope_stop(c)", Wrap::Async),
    ("inclause", 1, "in_clause()", Wrap::Plain),
    ("inscope", 1, "in_scope()", Wrap::Async),
    ("inscope2", 1, "in_scope2()", Wrap::Async),
    ("inblock", 1, "in_block(c)", Wrap::Plain),
    ("seqinhandle", 2, "in_both_handle()", Wrap::Plain),
    ("seqparam", 2, "run_two(do_two)", Wrap::Plain),
    ("direct", 1, "if c { solo() }", Wrap::Plain),
];

/// The callees of the cases whose clause changes `t` after its `resume`
/// (at `Post` of the `handle`): zero times, one time or two times.
const POST_CALLEES: [&str; 8] = [
    "", "maybe", "twice", "loop", "inhandle", "inblock", "direct", "inscope",
];

/// The frame of the `handle` of a case.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Wrap {
    /// No frame.
    Plain,
    /// A handler of `Fail` in `case`, around the `handle`.
    FailIn,
    /// A handler of `Fail` in `case`, around the `handle`, whose clause
    /// reads `t`.
    FailPeek,
    /// `case` can fail: `main` handles `Fail`.
    FailOut,
    /// A handler of `Stop` with no resume, around the `handle`.
    Stop,
    /// `case` and `main` perform `async`.
    Async,
    /// No frame, and the clause of `tres` (of the handler outside the
    /// handler of the case) does not resume: a perform of `tres` aborts
    /// to that handler.
    Land,
    /// As `FailIn`, and as `Land`.
    LandFailIn,
}

/// The callees that read `c`.
fn reads_c(run: &str) -> bool {
    run.contains("(c)") || run.contains("if c")
}

/// What the site does after the `handle`: the code before and after it.
const AFTERS: [(&str, &str, &str); 3] = [
    ("consume", "", "eat(t)"),
    ("leave", "", ""),
    ("ref", "let r = &t\n    ", "print(peek(r))\n    eat(t)"),
];

struct Case {
    name: String,
    /// The shape of the case for the histogram of the false positives: the
    /// callee (or `kept`), with `raw` for a value of `Raw`.
    shape: String,
    src: String,
    wrap: Wrap,
    /// The values of `(c, d)` for each run of the oracle.
    runs: Vec<(bool, bool)>,
}

fn case(
    init: &str,
    bodies: &[&str],
    (run, wrap): (&str, Wrap),
    after: (&str, &str),
    (raw, post): (bool, bool),
) -> String {
    let mut s = String::from(HEAD);
    let clauses = match bodies {
        [one] if post => format!("        fn solo() {{ resume(()); {one} }}\n"),
        [one] => format!("        fn solo() {{ {one}; resume(()) }}\n"),
        [one, two] => format!(
            "        fn one() {{ {one}; resume(()) }}\n        fn two() {{ {two}; resume(()) }}\n"
        ),
        _ => unreachable!(),
    };
    let eff = if bodies.len() == 1 {
        "One"
    } else if run.starts_with("tri") {
        "Tri"
    } else {
        "Ops"
    };
    // The handler of `Tri` in the case has the clauses `uno` and `duo` (the
    // bodies of `one` and `two`), and no clause of `tres`: a handler
    // outside it runs `tres` (a first operation that the inner handler does
    // not serve).
    let clauses = if eff == "Tri" {
        clauses
            .replace("fn one()", "fn uno()")
            .replace("fn two()", "fn duo()")
    } else {
        clauses
    };
    let inner = format!("handle {eff} {{\n{clauses}    }} in {{ {run} }}");
    let inner = if eff == "Tri" {
        let back = if matches!(wrap, Wrap::Land | Wrap::LandFailIn) {
            ""
        } else {
            "; resume(())"
        };
        format!("handle Tri {{ fn tres() {{ print(3){back} }} }} in {{\n    {inner}\n    }}")
    } else {
        inner
    };
    let (row, handled) = match wrap {
        Wrap::Plain | Wrap::Land => ("", inner),
        Wrap::FailIn | Wrap::LandFailIn => (
            "",
            format!("handle Fail {{ fn fail(m) {{ print(m) }} }} in {{\n    {inner}\n    }}"),
        ),
        Wrap::FailPeek => (
            "",
            format!(
                "handle Fail {{ fn fail(m) {{ print(peek(&t)) }} }} in {{\n    {inner}\n    }}"
            ),
        ),
        Wrap::FailOut => (" / fail", inner),
        Wrap::Stop => (
            "",
            format!("handle Stop {{ fn stop() {{ print(1) }} }} in {{\n    {inner}\n    }}"),
        ),
        Wrap::Async => (" / async", inner),
    };
    let code = format!(
        "fn case(c: bool, d: bool){row} {{\n    {init}\n    {}{handled}\n    {}\n}}\n",
        after.0, after.1
    );
    let _ = write!(s, "{}", if raw { raw_text(&code) } else { code });
    s
}

fn cases() -> Vec<Case> {
    let mut out = Vec::new();
    for (iname, init) in INITS {
        for (aname, pre, post) in AFTERS {
            let mut shapes: Vec<Vec<(&str, &str)>> = BODIES.iter().map(|b| vec![*b]).collect();
            for a in BODIES {
                for b in BODIES {
                    shapes.push(vec![a, b]);
                }
            }
            for (shape, (cname, _, run, wrap)) in shapes
                .iter()
                .flat_map(|sh| CALLEES.iter().map(move |cl| (sh, *cl)))
                .filter(|(sh, cl)| sh.len() == cl.1)
            {
                let names: Vec<&str> = shape.iter().map(|b| b.0).collect();
                let bodies: Vec<&str> = shape.iter().map(|b| b.1).collect();
                // Only `work(c)` reads `c`.
                let two = reads_c(run);
                let branch = bodies.iter().any(|b| b.contains("if d"));
                let mut runs = Vec::new();
                for c in [true, false] {
                    for d in [true, false] {
                        if (two || c) && (branch || d) {
                            runs.push((c, d));
                        }
                    }
                }
                let callee = if cname.is_empty() {
                    String::new()
                } else {
                    format!("{cname}_")
                };
                // A value with no `on abort` matters only where an abort
                // leaves the function.
                let raws: &[bool] = if wrap == Wrap::FailOut {
                    &[false, true]
                } else {
                    &[false]
                };
                // The clause can change `t` after its `resume` too.
                let posts: &[bool] = if POST_CALLEES.contains(&cname) && bodies.len() == 1 {
                    &[false, true]
                } else {
                    &[false]
                };
                for &raw in raws {
                    for &after_resume in posts {
                        let kind = match (raw, after_resume) {
                            (true, _) => "raw",
                            (false, true) => "post",
                            (false, false) => "",
                        };
                        out.push(Case {
                            name: format!("{kind}{iname}_{callee}{}_{aname}", names.join("_")),
                            shape: format!(
                                "{kind}{}{}",
                                if kind.is_empty() { "" } else { " " },
                                if cname.is_empty() { run } else { cname }
                            ),
                            src: case(init, &bodies, (run, wrap), (pre, post), (raw, after_resume)),
                            wrap,
                            runs: runs.clone(),
                        });
                    }
                }
            }
        }
    }
    out.extend(kept_cases());
    out.extend(mixed_cases());
    out.extend(multi_cases());
    out
}

/// The cases where the handled body itself (not a clause) gives `t` a new
/// value and moves it, with an abort point that a clause can stop: the
/// name, the value of `t` before the `handle` and the code of the handled
/// body. `STOP` is the abort point that a clause stops, and `PAST` an abort
/// point that leaves the function (only in the cases with a `Stop` handler).
const KEPT_BODIES: [(&str, &str, &str); 5] = [
    // `t` is live at the stop.
    (
        "live",
        "none",
        "t = Some(begin(2)); STOP; PAST; eat(t); t = None",
    ),
    // `t` is empty again before the stop.
    (
        "gone",
        "none",
        "t = Some(begin(2)); eat(t); t = None; STOP; PAST",
    ),
    // `t` is moved before the stop.
    (
        "moved",
        "none",
        "t = Some(begin(2)); eat(t); STOP; PAST; t = None",
    ),
    // `t` is live before the `handle`, and live at the stop and at the end.
    ("renew", "live", "eat(t); t = Some(begin(2)); STOP; PAST"),
    // `t` is live before the `handle` and at the stop, and the handled body
    // moves it after the stop.
    ("pre", "live", "STOP; PAST; eat(t); t = None"),
];

/// The handlers of [`kept_cases`].
#[derive(Clone, Copy, PartialEq, Eq)]
enum Keep {
    /// A handler of `Fail` stops the abort of `fail_if(c)`.
    In,
    /// A handler of `Stop` stops the abort of `stop_if(c)`, and the abort of
    /// `fail_if(d)` goes past the function (`main` handles it).
    Past,
    /// As `Past`, in a handled body of a handler of `Fail` that stops the
    /// abort of `fail_if(d)`.
    Nest,
    /// A handler of `Fail` stops the abort of `fail_if(c)` in a handled body
    /// of a handler of `Stop` inside its handled body.
    Outer,
}

/// The cases of [`KEPT_BODIES`], for each [`Keep`]. The site consumes `t`
/// after the `handle`, or leaves it. Each case also runs with `Raw`, a type
/// with no `on abort`.
fn kept_cases() -> Vec<Case> {
    const STOP: &str = "fn stop() { print(1) }";
    const FAIL: &str = "fn fail(m) { print(m) }";
    let mut out = Vec::new();
    for (bname, init, body) in KEPT_BODIES {
        for keep in [Keep::In, Keep::Past, Keep::Nest, Keep::Outer] {
            let past = keep == Keep::Past;
            for (aname, after) in [("consume", "eat(t)"), ("leave", "")] {
                for raw in [false, true] {
                    let two = body
                        .replace("STOP", "stop_if(c)")
                        .replace("PAST", "fail_if(d)");
                    let one = body.replace("STOP", "fail_if(c)").replace("; PAST", "");
                    let (wrap, row, handled) = match keep {
                        Keep::Past => (
                            Wrap::FailOut,
                            " / fail",
                            format!("handle Stop {{ {STOP} }} in {{ {two} }}"),
                        ),
                        Keep::In => (
                            Wrap::Plain,
                            "",
                            format!("handle Fail {{ {FAIL} }} in {{ {one} }}"),
                        ),
                        Keep::Nest => (
                            Wrap::Plain,
                            "",
                            format!(
                                "handle Fail {{ {FAIL} }} in {{ handle Stop {{ {STOP} }} in {{ {two} }} }}"
                            ),
                        ),
                        Keep::Outer => (
                            Wrap::Plain,
                            "",
                            format!(
                                "handle Fail {{ {FAIL} }} in {{ handle Stop {{ {STOP} }} in {{ {one} }} }}"
                            ),
                        ),
                    };
                    let init = if init == "live" {
                        "let t = Some(begin(1))"
                    } else {
                        "let t: Option<Tx> = None"
                    };
                    let code = format!(
                        "fn case(c: bool, d: bool){row} {{\n    {init}\n    {handled}\n    {after}\n}}\n"
                    );
                    let mut runs = Vec::new();
                    for c in [true, false] {
                        for d in [true, false] {
                            if past || keep == Keep::Nest || d {
                                runs.push((c, d));
                            }
                        }
                    }
                    let kname = match keep {
                        Keep::In => "in",
                        Keep::Past => "past",
                        Keep::Nest => "nest",
                        Keep::Outer => "outer",
                    };
                    out.push(Case {
                        name: format!(
                            "kept{}_{bname}_{kname}_{aname}",
                            if raw { "raw" } else { "" }
                        ),
                        src: format!("{HEAD}{}", if raw { raw_text(&code) } else { code }),
                        shape: format!("{}kept_{bname}", if raw { "raw " } else { "" }),
                        wrap,
                        runs,
                    });
                }
            }
        }
    }
    out
}

/// The clauses of [`mixed_cases`]: a clause that ends the call and
/// returns, a clause that fails past the function, and a clause that
/// fails past the function through a call. (A failed assertion aborts
/// too, but the oracle cannot tell its fault from a fault of `t`.)
const MIXED: [(&str, &str); 3] = [
    ("ret", "print(1)"),
    ("fail", "fail(\"x\")"),
    ("failcall", "fail_if(true)"),
];

/// The cases of two clauses of one handler at one call node: the callee
/// performs `one` or `two` (`c`), directly or through one more call. Each
/// clause ends the call or aborts past the function. A clause that ends
/// the call must not spare `t` at the node if the other clause aborts past
/// the function: the abort unwinds `t` (W0602 for `Raw`).
fn mixed_cases() -> Vec<Case> {
    let mut out = Vec::new();
    for (an, a) in MIXED {
        for (bn, b) in MIXED {
            for (lname, run) in [("call", "work(c)"), ("call2", "work2(c)")] {
                for raw in [false, true] {
                    let fails = an != "ret" || bn != "ret";
                    let (wrap, row) = if fails {
                        (Wrap::FailOut, " / fail")
                    } else {
                        (Wrap::Plain, "")
                    };
                    let code = format!(
                        "fn work2(c: bool) / Ops {{ work(c) }}\n\
                         fn case(c: bool, d: bool){row} {{\n    \
                         let t = Some(begin(1))\n    \
                         handle Ops {{ fn one() {{ {a} }} fn two() {{ {b} }} }} in {{ {run} }}\n    \
                         eat(t)\n}}\n"
                    );
                    out.push(Case {
                        name: format!("mixed{}_{an}_{bn}_{lname}", if raw { "raw" } else { "" }),
                        shape: format!("{}mixed_{lname}", if raw { "raw " } else { "" }),
                        src: format!("{HEAD}{}", if raw { raw_text(&code) } else { code }),
                        wrap,
                        runs: vec![(true, true), (false, true)],
                    });
                }
            }
        }
    }
    out
}

/// The callees of [`multi_cases`]: `mone` or `mtwo` (`c`), and `mone`
/// and then `mtwo` after each resume, directly or through one more call.
/// In `held` the handled body holds `u` across a perform of `mtwo` (the
/// `once` operation), and in `held_m` across a perform of `mone` (W0503).
/// In `once` and `once2` the handled body itself performs only `mtwo`: such
/// a perform is not a `multi` point (`performs_once_at`), also next to the
/// clause of `mone`. In `direct` and `directafter` the handled body itself
/// performs `mone` (the `multi` operation): the abort of the clause of
/// `mtwo` in a later run of the rest of the handled body goes to the
/// landing of the local handler, not past it.
const MULTI_CALLEES: [(&str, &str); 10] = [
    ("either", "workm(c)"),
    ("either2", "workm2(c)"),
    ("after", "workma()"),
    ("after2", "workma2()"),
    ("held", "let u = Some(begin(2)); mtwo(); eat(u)"),
    (
        "held_m",
        "let u = Some(begin(2)); if mone() { mtwo() }; eat(u)",
    ),
    ("once", "mtwo()"),
    ("once2", "if c { mtwo() } else { print(1) }"),
    ("direct", "if c { if mone() { print(1) } } else { mtwo() }"),
    ("directafter", "if mone() { mtwo() }"),
];

/// The functions of [`multi_cases`]: an effect with a `multi` operation.
const MULTI_HEAD: &str = "effect M { multi fn mone() -> bool, fn mtwo() }
fn workm(c: bool) / M { if c { if mone() { print(1) } } else { mtwo() } }
fn workm2(c: bool) / M { workm(c) }
fn workma() / M { if mone() { mtwo() } }
fn workma2() / M { workma() }
";

/// The cases of a clause that resumes two times (a `multi` handler whose
/// rest of the handled body runs again at `Post`) next to a clause of the
/// same handler at the same call node ([`MIXED`]). A spare at `Post`
/// (`quiet_reruns`) must not hold if the other clause aborts past the
/// function. With a clause that returns, the spare at `Post` holds: the
/// effects mirror gives the handler the effect `EFF_MIXED` (a `multi`
/// operation that copies only the frames of the handled body), so these
/// bodies are in the proof fragment.
fn multi_cases() -> Vec<Case> {
    let mut out = Vec::new();
    for (pn, pre) in MULTI_PRE {
        for (gn, land) in MULTI_LAND {
            if pn.is_empty() && !gn.is_empty() {
                continue;
            }
            multi_land_cases(&mut out, (pn, pre), (gn, land));
        }
    }
    out
}

/// Where the failures of the clauses of [`multi_cases`] land: past the
/// function (`case` can fail); at a local handler of `Fail` around the
/// `handle`, with `t` outside it (`lout`: the failure does not unwind
/// `t`); or at a local handler of `Fail` around the `handle` and `t`
/// (`lin`: the failure unwinds `t`, W0602 for `Raw`).
const MULTI_LAND: [(&str, Land); 3] = [("", Land::Past), ("lout", Land::Out), ("lin", Land::In)];

/// The place of the handler of `Fail` of a case of [`MULTI_LAND`].
#[derive(Clone, Copy, PartialEq, Eq)]
enum Land {
    Past,
    Out,
    In,
}

/// The cases of [`multi_cases`] for one prefix of the clause of `mone` and
/// one landing of its failure.
fn multi_land_cases(out: &mut Vec<Case>, (pn, pre): (&str, &str), (gn, land): (&str, Land)) {
    const FH: &str = "handle Fail { fn fail(m) { print(m) } } in";
    for (bn, b) in MIXED {
        for (lname, run) in MULTI_CALLEES {
            for raw in [false, true] {
                // Left out: a `Raw` value, a clause of `mone` that can
                // fail past the function or to a local handler around
                // `t`, and a handled body that performs only `mtwo`
                // ([`MULTI_PRE`]). The checker accepts it and the run
                // is clean, but the effects mirror takes the abort edge
                // of the perform of `mtwo` for an abort that unwinds
                // `t`, so the body has no proof (a gap of the mirror
                // that is also on `main`).
                let unwinds = land != Land::Out;
                let only_mtwo = lname == "once" || (lname == "once2" && land == Land::In);
                if raw && !pn.is_empty() && unwinds && only_mtwo {
                    continue;
                }
                let h = format!(
                    "handle M {{ fn mone() {{ {pre}resume(true); resume(false) }} \
                     fn mtwo() {{ {b} }} }} in {{ {run} }}"
                );
                let (wrap, row, body) = match land {
                    Land::Past => (
                        Wrap::FailOut,
                        " / fail",
                        format!("let t = Some(begin(1))\n    {h}\n    eat(t)"),
                    ),
                    Land::Out => (
                        Wrap::Plain,
                        "",
                        format!("let t = Some(begin(1))\n    {FH} {{ {h} }}\n    eat(t)"),
                    ),
                    Land::In => (
                        Wrap::Plain,
                        "",
                        format!("{FH} {{\n    let t = Some(begin(1))\n    {h}\n    eat(t) }}"),
                    ),
                };
                let code =
                    format!("{MULTI_HEAD}fn case(c: bool, d: bool){row} {{\n    {body}\n}}\n");
                let runs = if pn.is_empty() {
                    vec![(true, true), (false, true)]
                } else {
                    vec![(true, true), (false, true), (true, false)]
                };
                out.push(Case {
                    name: format!("multi{}{pn}{gn}_{bn}_{lname}", if raw { "raw" } else { "" }),
                    shape: format!("{}multi{pn}{gn}_{lname}", if raw { "raw " } else { "" }),
                    src: format!("{HEAD}{}", if raw { raw_text(&code) } else { code }),
                    wrap,
                    runs,
                });
            }
        }
    }
}

/// The code of the clause of `mone` in [`multi_cases`] before its first
/// `resume`: none, a failure past the function, or a failure past the
/// function through a call (on `d`). The failure unwinds `t`, but it copies
/// no frame: the clause resumes only the handled body.
const MULTI_PRE: [(&str, &str); 3] = [
    ("", ""),
    ("pfail", "fail(\"y\"); "),
    ("pfailcall", "fail_if(d); "),
];

/// The `main` of a case that calls `case(c, d)` (`call`).
fn main_of(c: &Case, call: &str) -> String {
    match c.wrap {
        Wrap::FailOut => {
            format!("fn main() {{ handle Fail {{ fn fail(m) {{ print(m) }} }} in {{ {call} }} }}\n")
        }
        Wrap::Async => format!("fn main() / async {{ {call} }}\n"),
        _ => format!("fn main() {{ {call} }}\n"),
    }
}

/// Writes the program of a case whose `main` calls `case(x, y)` to a file
/// in `d`, and returns its path.
fn program(c: &Case, d: &Path, (x, y): (bool, bool)) -> PathBuf {
    let p = d.join(format!("{}_{x}_{y}.wf", c.name));
    std::fs::write(
        &p,
        format!("{}{}", c.src, main_of(c, &format!("case({x}, {y})"))),
    )
    .unwrap();
    p
}

/// The result of one case.
struct Outcome {
    /// The checker rejects the program.
    rejected: bool,
    /// The oracle finds a fault in a run.
    fault: bool,
    /// The text of the check.
    text: String,
    /// The bodies of the soundness gap ([`gap_of`]).
    gap: Vec<String>,
}

/// Checks a case, runs it with each value of `runs`, and gets its proof
/// coverage. The program of `case(true, true)` is the program that the
/// test checks, and each case runs it: the check, that run and the proof
/// coverage use one check. Each other run checks its own program, as
/// `weft run` does.
fn outcome(c: &Case, d: &Path) -> Outcome {
    let p = program(c, d, (true, true));
    let (pkg, checked) = check(&p);
    let mut fault = false;
    for &run in &c.runs {
        let f = if run == (true, true) {
            faults(&pkg, &checked)
        } else {
            let (pkg, checked) = check(&program(c, d, run));
            faults(&pkg, &checked)
        };
        fault |= f;
    }
    Outcome {
        rejected: !checked.ok(),
        fault,
        text: check_text(&pkg, &checked),
        gap: gap_of(&checked),
    }
}

/// The cases and their outcomes. `CLAUSE_VALUES_ONLY=text` keeps only the
/// cases whose name has `text`. The two tests use the same outcomes: the
/// first test that asks for them computes them one time, with one thread
/// for each available core. Each thread takes the next case that no
/// thread took.
fn outcomes() -> &'static [(Case, Outcome)] {
    static ALL: OnceLock<Vec<(Case, Outcome)>> = OnceLock::new();
    ALL.get_or_init(|| {
        let only = std::env::var("CLAUSE_VALUES_ONLY").unwrap_or_default();
        let all: Vec<Case> = cases()
            .into_iter()
            .filter(|c| c.name.contains(&only))
            .collect();
        let d = differential::dir("clause_values");
        let done = differential::in_parallel(&all, |c| outcome(c, &d));
        all.into_iter().zip(done).collect()
    })
}

#[test]
fn each_fault_of_a_clause_value_is_an_error() {
    let results = outcomes();
    let mut holes = Vec::new();
    let mut fps = Vec::new();
    let mut hist: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    for (c, o) in results {
        let (name, text) = (&c.name, &o.text);
        // A program that does not type-check, or with an effect that no
        // handler handles, is a bug of the test.
        assert!(
            !["error[W00", "error[W01", "error[W08"]
                .iter()
                .any(|c| text.contains(c)),
            "{name} does not type-check:\n{text}"
        );
        if o.fault && !o.rejected {
            holes.push(name.clone());
        }
        if o.rejected && !o.fault {
            fps.push(name.clone());
            if std::env::var_os("CLAUSE_VALUES_FP").is_some() {
                eprintln!("fp: {name}: {}", fp_kind(&c.src, text));
            }
            let key = format!("{} {}", c.shape, fp_kind(&c.src, text));
            *hist.entry(key).or_default() += 1;
        }
    }
    eprintln!(
        "clause values: {} programs, {} rejected with no fault (false positives): {fps:?}",
        results.len(),
        fps.len()
    );
    let mut top: Vec<_> = hist.into_iter().collect();
    top.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    eprintln!("false positives by shape and error:");
    for (k, n) in &top {
        eprintln!("  {n:5} {k}");
    }
    assert!(
        holes.is_empty(),
        "the oracle faults, the checker accepts: {holes:?}"
    );
}

/// The kind of a false positive: the codes of its errors, each with `@resume`
/// if its line has a `resume` (W0602 there is by design, ADR 0005), with
/// `ref` if the site takes a reference before the `handle`.
fn fp_kind(src: &str, text: &str) -> String {
    let lines: Vec<&str> = src.lines().collect();
    let mut codes = std::collections::BTreeSet::new();
    let mut it = text.lines().peekable();
    while let Some(l) = it.next() {
        let Some(rest) = l.strip_prefix("error[") else {
            continue;
        };
        let code = rest.split(']').next().unwrap_or("?");
        let line = it
            .peek()
            .and_then(|at| at.rsplit(".wf:").next())
            .and_then(|lc| lc.split(':').next())
            .and_then(|n| n.parse::<usize>().ok());
        let at = line
            .and_then(|n| lines.get(n.wrapping_sub(1)))
            .is_some_and(|x| x.contains("resume("));
        codes.insert(format!("{code}{}", if at { "@resume" } else { "" }));
    }
    let refs = if src.contains("let r = &t") {
        " ref"
    } else {
        ""
    };
    format!("{}{refs}", codes.into_iter().collect::<Vec<_>>().join(","))
}

/// The most bodies of the cases that have no proof while the checker
/// accepts their function (the soundness gap of track P,
/// `weft_check::proof::GapClass`), at the last count. When a change closes
/// a part of the gap, decrease the count.
///
/// The first count was 265 (each in `case` of a clean program): 111 with
/// "an abort path that ends a linear value" (`unwound_at` at a node of the
/// normal path), 105 with "a linear value that another body shares", 48
/// with "a linear value of a handled body and its site" and one with "a
/// value that a local handler spares". The changes of the effects mirror
/// of `weft_sema::factgen::eff_embed` brought it to 2: two
/// `seqfail` cases where the clause of `one` gives `t` a new value and the
/// clause of `two` gives it an empty value, in a handled body that a
/// clause of `Fail` stops (a linear value of a handled body and its site).
/// The glue then let the site acquire such a value after the `handle` also
/// when a node of the handled body ends it. The validation checks each
/// node of the handled body, and the count is 0.
const GAP_BODIES: usize = 0;

/// The proof coverage of the cases: each body with no proof whose function
/// the checker accepts is in the gap. The count must not grow.
#[test]
fn the_proof_gap_of_the_clause_values_does_not_grow() {
    let results = outcomes();
    let mut reasons: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    let mut gap = 0;
    for (c, o) in results {
        for b in &o.gap {
            gap += 1;
            let why = b.split_once("] ").map_or(b.as_str(), |(_, w)| w);
            *reasons.entry(why.to_string()).or_default() += 1;
            if std::env::var_os("CLAUSE_VALUES_GAP").is_some() {
                eprintln!("gap: {}: {b}", c.name);
            }
        }
    }
    let mut top: Vec<_> = reasons.into_iter().collect();
    top.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    eprintln!(
        "clause values: {} programs, soundness gap: {gap} bodies",
        results.len()
    );
    for (r, n) in &top {
        eprintln!("  {n:5} {r}");
    }
    // The gap is empty. (`<=` with a floor of 0 is `==`.)
    assert_eq!(
        gap, GAP_BODIES,
        "the soundness gap of the clause values grows: {gap}, at most {GAP_BODIES}"
    );
}

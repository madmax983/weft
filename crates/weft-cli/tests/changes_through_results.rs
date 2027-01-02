//! Code that a callee runs changes or reads a place of its caller through the
//! result of an operation (hole hunt round 82).
//!
//! `fn mid(e: &Vec<u64>) / G { let r = &e[0]; clearer(); print(r) }`, where
//! `clearer` does `g().clear()` and the handler of `G` is in the caller of
//! `mid` and gives back the place of `e`. Also with a task of `mid` that has
//! the place (a race), and with a read next to a task that writes.
//!
//! The tests make each combination of the tables. `RESULT_CHANGES_FROM` and
//! `RESULT_CHANGES_COUNT` (also `HELD_CHANGES_..` and `RESULT_READS_..`) select
//! some of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes};

/// The items of each program with a change.
const HEAD: &str = "struct K { v: Vec<u64>, n: u64 }
struct F { f: fn() }
effect G { fn g() -> &Vec<u64> }
effect Q { fn q() }
fn two(g: fn()) { g() }
fn clearer() / G { g().clear() }
fn clearer2() / G { clearer() }
fn mkc() -> fn() / G { || clearer() }
";

/// How the code changes the place: what comes before, and the change.
const CHANGES: [(&str, &str); 22] = [
    ("", "g().clear()"),
    ("", "clearer()"),
    ("", "clearer2()"),
    ("let h = || clearer();", "h()"),
    ("let h = || g().clear();", "h()"),
    ("let h0 = || clearer(); let h = || h0();", "h()"),
    ("let m = || || clearer(); let h = m();", "h()"),
    ("let h = mkc();", "h()"),
    ("let h = || clearer();", "two(h)"),
    ("", "two(clearer)"),
    ("", "two(|| clearer())"),
    ("", "two(|| g().clear())"),
    ("let h = clearer;", "h()"),
    ("let h = F { f: || clearer() }; let k = h.f;", "k()"),
    (
        "",
        "handle Q { fn q() { clearer(); resume(()) } } in { q() }",
    ),
    (
        "",
        "handle Q { fn q() { g().clear(); resume(()) } } in { q() }",
    ),
    (
        "",
        "handle Q { fn q() { resume(()) } } in { q(); clearer() }",
    ),
    (
        "let h = || clearer();",
        "handle Q { fn q() { h(); resume(()) } } in { q() }",
    ),
    (
        "",
        "handle Q { fn q() { resume(()); two(clearer) } } in { q() }",
    ),
    ("", "scope { s => clearer() }"),
    ("", "for i in 0..1 { clearer() }"),
    ("let h = || print(g().len());", "h()"),
];

/// How the function holds a reference to the place around the change.
const HOLDS: [(&str, &str); 7] = [
    ("let r = &e[0];", "print(r)"),
    ("let r = &e[0]; let p = || print(r);", "p()"),
    ("for r in e {", "print(r) }"),
    ("scope { s => s.spawn(|| print(e.len()));", "}"),
    (
        "scope { s => let t = s.spawn(|| print(e.len()));",
        "t.join() }",
    ),
    ("scope { s => s.spawn(|| e.push(1));", "}"),
    ("let r = [&e[0]];", "print(r[0])"),
];

/// Where the code is: the functions, and the run.
const PLACES: [(&str, &str); 6] = [
    ("fn mid(e: &Vec<u64>) / G, async, mut(e) { PRE }", "mid(&X)"),
    ("fn mid(e: &Vec<u64>) / G, async { PRE }", "mid(&X)"),
    (
        "fn mid1(e: &Vec<u64>) / G, async { PRE }\nfn mid(e: &Vec<u64>) / G, async { mid1(e) }",
        "mid(&X)",
    ),
    ("", "{ let w = |e: &Vec<u64>| { PRE }; w(&X) }"),
    ("", "{ let e = &X; PRE }"),
    ("fn mid(e: &Vec<u64>) / G, async { PRE }", "two(|| mid(&X))"),
];

/// How the function holds a reference that the value `f` gave back.
const RESULT_HOLDS: [(&str, &str); 6] = [
    ("let r = &f()[0];", "print(r)"),
    ("let r = f();", "print(r[0])"),
    ("let r = &f()[0]; let p = || print(r);", "p()"),
    ("for r in f() {", "print(r) }"),
    ("let r = f(); scope { s => s.spawn(|| print(r.len()));", "}"),
    ("let r = [&f()[0]];", "print(r[0])"),
];

/// Where that code is: the functions, and the run.
const RESULT_PLACES: [(&str, &str); 7] = [
    ("fn mid(f: fn() -> &Vec<u64>) / G, async { PRE }", "mid(|| &X)"),
    ("fn mid1(f: fn() -> &Vec<u64>) / G, async { PRE }\nfn mid(f: fn() -> &Vec<u64>) / G, async { mid1(f) }", "mid(|| &X)"),
    ("fn mid1(f: fn() -> &Vec<u64>) / G, async { PRE }\nfn mid(f: fn() -> &Vec<u64>) / G, async { mid1(|| f()) }", "mid(|| &X)"),
    ("fn mid<T>(t: T, f0: fn(T) -> &Vec<u64>) / G, async { let f = || f0(t); PRE }", "mid(0, |u| &X)"),
    ("struct S { q: fn() -> &Vec<u64> }\nfn mid(z: S) / G, async { let f = z.q; PRE }", "mid(S { q: || &X })"),
    ("", "{ let w = |f: fn() -> &Vec<u64>| { PRE }; w(|| &X) }"),
    ("fn mid(f: fn() -> &Vec<u64>) / G, async { PRE }", "two(|| mid(|| &X))"),
];

/// The items of each program with a read.
const READ_HEAD: &str = "struct F { f: fn() }
effect G { fn g() -> &Vec<u64> }
effect Q { fn q() }
fn two(g: fn()) { g() }
fn rdr() / G { print(g().len()) }
fn rdr0() / G { let a = g(); print(a[0]) }
fn rdr2() / G { rdr() }
fn mkc() -> fn() / G { || rdr() }
fn lenr(v: &Vec<u64>) { print(v.len()) }
";

/// How the code reads the place.
const READS: [(&str, &str); 18] = [
    ("", "print(g().len())"),
    ("", "let a = g(); print(a[0])"),
    ("", "lenr(g())"),
    ("", "rdr()"),
    ("", "rdr0()"),
    ("", "rdr2()"),
    ("let h = || rdr();", "h()"),
    ("let h = || print(g().len());", "h()"),
    ("let m = || || rdr(); let h = m();", "h()"),
    ("let h = mkc();", "h()"),
    ("let h = || rdr();", "two(h)"),
    ("", "two(rdr)"),
    ("", "two(|| print(g().len()))"),
    ("let h = F { f: || rdr() }; let k = h.f;", "k()"),
    ("", "handle Q { fn q() { rdr(); resume(()) } } in { q() }"),
    (
        "",
        "handle Q { fn q() { print(g().len()); resume(()) } } in { q() }",
    ),
    (
        "let h = || rdr();",
        "handle Q { fn q() { h(); resume(()) } } in { q() }",
    ),
    (
        "",
        "handle Q { fn q() { resume(()); two(rdr) } } in { q() }",
    ),
];

/// How a task writes the place at the same time.
const TASKS: [&str; 4] = [
    "scope { s => s.spawn(|| e.push(1)); RUN }",
    "scope { s => let t = s.spawn(|| e.push(1)); RUN; t.join() }",
    "scope { s => s.spawn(|| { RUN }); e.push(1) }",
    "{ let w = || e.push(1); scope { s => s.spawn(w); RUN } }",
];

/// Where the code is.
const READ_PLACES: [(&str, &str); 5] = [
    ("fn mid(e: &Vec<u64>) / G, async, mut(e) { PRE }", "mid(&x)"),
    ("fn mid1(e: &Vec<u64>) / G, async, mut(e) { PRE }\nfn mid(e: &Vec<u64>) / G, async, mut(e) { mid1(e) }", "mid(&x)"),
    ("", "{ let w = |e: &Vec<u64>| { PRE }; w(&x) }"),
    ("", "{ let e = &x; PRE }"),
    ("fn mid(e: &Vec<u64>) / G, async, mut(e) { PRE }", "two(|| mid(&x))"),
];

/// Takes the next part of a program number.
const fn take(n: &mut usize, len: usize) -> usize {
    let part = *n % len;
    *n /= len;
    part
}

/// The program with the items `head` that runs `run` with a handler that gives
/// back `given`.
fn whole(head: &str, top: &str, given: &str, run: &str) -> String {
    format!(
        "{head}{top}\nfn main() / async {{\n let x: Vec<u64> = [1]; let y: Vec<u64> = [2]\n \
         handle G {{ fn g() {{ resume(&{given}) }} }} in {{ {run} }}\n print(x.len())\n}}\n"
    )
}

/// The place that the clause gives back: the one of the argument, or another.
const GIVEN: [&str; 2] = ["x", "y"];

/// The program with a change with number `seed`, with a way to hold the place
/// of `holds` and a place for the code of `places`.
fn change(seed: u64, holds: &[(&str, &str)], places: &[(&str, &str)]) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (before, code) = CHANGES[take(&mut n, CHANGES.len())];
    let (hold, then) = holds[take(&mut n, holds.len())];
    let (top, run) = places[take(&mut n, places.len())];
    let given = GIVEN[n];
    let body = format!("{before} {hold} {code}; {then}");
    let run = run.replace("PRE", &body).replace('X', "x");
    (
        whole(HEAD, &top.replace("PRE", &body), given, &run),
        format!("{body} | {run} | {given}"),
    )
}

/// The program with a read with number `seed`.
fn read(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (before, code) = READS[take(&mut n, READS.len())];
    let task = TASKS[take(&mut n, TASKS.len())];
    let (top, run) = READ_PLACES[take(&mut n, READ_PLACES.len())];
    let given = GIVEN[n];
    let body = format!("{before} {}", task.replace("RUN", code));
    let run = run.replace("PRE", &body);
    (
        whole(READ_HEAD, &top.replace("PRE", &body), given, &run),
        format!("{body} | {run} | {given}"),
    )
}

#[test]
fn a_change_through_the_result_of_an_operation() {
    let all = CHANGES.len() * HOLDS.len() * PLACES.len() * GIVEN.len();
    let results = outcomes("RESULT_CHANGES", u64::try_from(all).unwrap(), |n| {
        change(n, &HOLDS, &PLACES)
    });
    assert_sound("RESULT_CHANGES", &results);
    // The tables have many programs with a fault, and many that pass.
    if results.len() == all {
        let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
        let passed = results.iter().filter(|(_, o)| !o.rejected).count();
        assert!(faults >= 800 && passed >= 700, "{faults} {passed}");
    }
}

#[test]
fn a_change_of_a_place_that_a_value_gave_back() {
    let all = CHANGES.len() * RESULT_HOLDS.len() * RESULT_PLACES.len() * GIVEN.len();
    let results = outcomes("HELD_CHANGES", u64::try_from(all).unwrap(), |n| {
        change(n, &RESULT_HOLDS, &RESULT_PLACES)
    });
    assert_sound("HELD_CHANGES", &results);
    if results.len() == all {
        let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
        let passed = results.iter().filter(|(_, o)| !o.rejected).count();
        assert!(faults >= 700 && passed >= 100, "{faults} {passed}");
    }
}

#[test]
fn a_read_through_the_result_of_an_operation() {
    let all = READS.len() * TASKS.len() * READ_PLACES.len() * GIVEN.len();
    let results = outcomes("RESULT_READS", u64::try_from(all).unwrap(), read);
    assert_sound("RESULT_READS", &results);
    if results.len() == all {
        let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
        let passed = results.iter().filter(|(_, o)| !o.rejected).count();
        assert!(faults >= 400 && passed >= 200, "{faults} {passed}");
    }
}

//! A function performs effects, and it runs a function value that performs
//! effects of the caller too (hole hunt round 59).
//!
//! `fn f(g: fn()) / A, B, D { g(); b(1); d(1) }` with `f(|| { a(1) })`: the
//! clause of `a` stores a reference, the clause of `b` makes it invalid and the
//! clause of `d` reads it. The summary of `f` has the order of its own
//! performs only. The operation of the function value comes through a captured
//! capability, so the facts had no order for it.
//!
//! The test makes each combination of an order of the operations, a callee, a
//! variable, a form of the clauses and a changed list.
//! `CALLBACK_OPERATIONS_FROM` and `CALLBACK_OPERATIONS_COUNT` select some of
//! them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes};

/// The effects of each program.
const HEAD: &str = "effect A { fn a(k: u64) }
effect B { fn b(k: u64) }
effect D { fn d(k: u64) }
";

/// A callee and its call. `X`, `Y` and `Z` are the operations in their order.
const CALLS: [(&str, &str, &str); 9] = [
    (
        "callback first",
        "fn f(g: fn()) / A, B, D { g(); Y; Z; () }",
        "f(|| { X; () })",
    ),
    (
        "callback between",
        "fn f(g: fn()) / A, B, D { X; g(); Z; () }",
        "f(|| { Y; () })",
    ),
    (
        "callback last",
        "fn f(g: fn()) / A, B, D { X; Y; g() }",
        "f(|| { Z; () })",
    ),
    (
        "callback with two",
        "fn f(g: fn()) / A, B, D { X; g() }",
        "f(|| { Y; Z; () })",
    ),
    (
        "two callbacks",
        "fn f(g: fn(), h: fn()) / A, B, D { g(); Y; h() }",
        "f(|| { X; () }, || { Z; () })",
    ),
    (
        "own and callback",
        "fn f(g: fn()) / A, B, D { X; Y; g(); Z; () }",
        "f(|| { X; Y; () })",
    ),
    (
        "all in the callback",
        "fn f(g: fn()) / A, B, D { g() }",
        "f(|| { X; Y; Z; () })",
    ),
    (
        "callback in a loop",
        "fn f(g: fn()) / A, B, D { for i in 0..2 { g() }; Z; () }",
        "f(|| { X; Y; () })",
    ),
    (
        "callback of a callback",
        "fn e(g: fn()) { g() }\nfn f(g: fn()) / A, B, D { e(g); Y; Z; () }",
        "f(|| { X; () })",
    ),
];

/// The orders of the operations.
const ORDERS: [[&str; 3]; 6] = [
    ["a(1)", "b(1)", "d(1)"],
    ["a(1)", "d(1)", "b(1)"],
    ["b(1)", "a(1)", "d(1)"],
    ["b(1)", "d(1)", "a(1)"],
    ["d(1)", "a(1)", "b(1)"],
    ["d(1)", "b(1)", "a(1)"],
];

/// A variable: its name, its declaration, a store of a reference into `w`,
/// and a read.
const HOLDERS: [(&str, &str, &str, &str); 4] = [
    ("reference", "let m = &v[0];", "m = &w[0]", "print(m)"),
    ("tuple", "let m = (&v[0], 1);", "m.0 = &w[0]", "print(m.0)"),
    (
        "list",
        "let m: Vec<&u64> = [];",
        "m.push(&w[0])",
        "for i in 0..m.len() { print(m[i]) }",
    ),
    (
        "function",
        "let m: fn() = || ();",
        "{ m = || print(w[0]) }",
        "m()",
    ),
];

/// The form of the clauses, with the code `C`.
const CLAUSES: [(&str, &str); 2] = [
    ("clause", "C; resume(())"),
    (
        "closure in a clause",
        "let q = || { C; () }; q(); resume(())",
    ),
];

/// The list that the clause of `b` changes: with `x`, each program is clean.
const LISTS: [&str; 2] = ["w", "x"];

/// Takes the next part of a program number.
const fn take(n: &mut usize, len: usize) -> usize {
    let part = *n % len;
    *n /= len;
    part
}

/// The program with number `seed`.
fn program(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (call, callee, run) = CALLS[take(&mut n, CALLS.len())];
    let order = ORDERS[take(&mut n, ORDERS.len())];
    let (holder, decl, store, read) = HOLDERS[take(&mut n, HOLDERS.len())];
    let (form, clause) = CLAUSES[take(&mut n, CLAUSES.len())];
    let list = LISTS[take(&mut n, LISTS.len())];
    let fill = |s: &str| {
        s.replace('X', order[0])
            .replace('Y', order[1])
            .replace('Z', order[2])
    };
    let code = |c: &str| clause.replacen('C', c, 1);
    let (a, b, d) = (code(store), code(&format!("{list}.clear()")), code(read));
    let start = "let v: Vec<u64> = [1]; let w: Vec<u64> = [2]; let x: Vec<u64> = [3];";
    (
        format!(
            "{HEAD}{}\nfn main() {{ {start} {decl} handle A {{ fn a(k) {{ {a} }} }} in {{ \
             handle B {{ fn b(k) {{ {b} }} }} in {{ handle D {{ fn d(k) {{ {d} }} }} in {{ {}; () }} }} }} }}\n",
            fill(callee),
            fill(run),
        ),
        format!("{list}, {call}, {holder}, {form}, {}", order.join("; ")),
    )
}

#[test]
fn the_operations_of_a_callback_have_no_known_order() {
    let all = CALLS.len() * ORDERS.len() * HOLDERS.len() * CLAUSES.len() * LISTS.len();
    let results = outcomes("CALLBACK_OPERATIONS", u64::try_from(all).unwrap(), program);
    assert_sound("CALLBACK_OPERATIONS", &results);
    let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
    assert!(faults * 25 > results.len(), "{faults} of {}", results.len());
    for (c, o) in results.iter().filter(|(c, _)| c.kind.starts_with("x, ")) {
        assert!(!o.rejected, "a clean program is refused: {}", c.kind);
    }
}

//! A `multi` operation that a closure performs through other closures (hole
//! hunt round 72).
//!
//! `let zz = || { h(); f() }`, where the closure `h` performs an operation
//! whose clause resumes twice: the rest of `zz` runs again. The check did not
//! have this for a call of a closure in a closure body, so a closure `f` that
//! can run once ran twice.
//!
//! The test makes each combination of the tables.
//! `MULTI_THROUGH_CLOSURES_FROM` and `MULTI_THROUGH_CLOSURES_COUNT` select some
//! of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes};

/// The items of each program.
const HEAD: &str = "struct L<T> { l: T }
effect Pick { multi fn pick() -> bool }
fn take(v: Vec<u64>) { print(v.len()) }
fn picky() / Pick { if pick() { print(1) } }
fn two(g: fn()) { g() }
fn id<T>(t: T) -> T { t }
";

/// The code that performs the operation.
const PERFORMS: [&str; 3] = [
    "picky()",
    "{ if pick() { print(1) } }",
    "{ print(0); two(|| picky()) }",
];

/// The closure `h`, before the closure `zz` or in it, and its call.
const HELPERS: [(&str, &str, &str); 8] = [
    ("let h = || CODE;", "", "h()"),
    ("", "let h = || CODE;", "h()"),
    ("let i = || CODE; let h = || i();", "", "h()"),
    ("let mk = || || CODE;", "let h = mk();", "h()"),
    ("let h = || CODE;", "", "two(h)"),
    ("let h = || CODE;", "", "scope { s => h() }"),
    ("let t = L { l: || CODE };", "", "{ let h = t.l; h() }"),
    ("let h = || CODE;", "let i = id(h);", "i()"),
];

/// The closure `zz`, with the call `CALL`. The closure `f` runs after the call
/// (a bad program if the clause resumes twice).
const AFTER: [&str; 5] = [
    "let f = || take(u); CALL; f()",
    "let f = || take(u); CALL; two(f)",
    "let f = || take(u); let q = L { l: f }; CALL; let g = q.l; g()",
    "let f = || take(u); CALL; let y = || f(); y()",
    "let f = || take(u); if u0 > 0 { CALL }; f()",
];

/// The same with a run before the call, or with a closure that can run again.
const BEFORE: [&str; 3] = [
    "let f = || take(u); f(); CALL",
    "let f = || print(u.len()); CALL; f()",
    "CALL; let f = || take(u); f()",
];

/// How the program runs `zz`.
const RUNS: [&str; 3] = ["zz()", "two(zz)", "let y = || zz(); y()"];

/// Takes the next part of a program number.
const fn take(n: &mut usize, len: usize) -> usize {
    let part = *n % len;
    *n /= len;
    part
}

/// The number of programs: the bad ones, their twins with one `resume`, and
/// the ones with no value that lives across the call.
const ALL: usize = PERFORMS.len() * HELPERS.len() * RUNS.len() * (2 * AFTER.len() + BEFORE.len());

/// The program with number `seed`.
fn program(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let code = PERFORMS[take(&mut n, PERFORMS.len())];
    let (outer, inner, call) = HELPERS[take(&mut n, HELPERS.len())];
    let run = RUNS[take(&mut n, RUNS.len())];
    let (body, clause, bad) = if n < AFTER.len() {
        (AFTER[n], "resume(true); resume(false)", true)
    } else if n < 2 * AFTER.len() {
        (AFTER[n - AFTER.len()], "resume(true)", false)
    } else {
        let body = BEFORE[n - 2 * AFTER.len()];
        (body, "resume(true); resume(false)", false)
    };
    let outer = outer.replace("CODE", code);
    let inner = inner.replace("CODE", code);
    let body = body.replace("CALL", call);
    let text = format!(
        "let u0 = 1; {outer} let zz = || {{ {inner} let u: Vec<u64> = [1]; {body} }}; {run}"
    );
    (
        format!(
            "{HEAD}fn main() {{ handle Pick {{ fn pick() {{ {clause} }} }} in {{ {text} }} }}\n"
        ),
        format!("{}: {clause}: {text}", if bad { "bad" } else { "clean" }),
    )
}

#[test]
fn a_closure_runs_its_rest_again() {
    let results = outcomes(
        "MULTI_THROUGH_CLOSURES",
        u64::try_from(ALL).unwrap(),
        program,
    );
    assert_sound("MULTI_THROUGH_CLOSURES", &results);
    for (c, o) in &results {
        let clean = c.kind.starts_with("clean");
        assert_eq!(o.fault.is_some(), !clean, "the oracle: {}", c.kind);
        assert_eq!(o.rejected, !clean, "the checker: {}", c.kind);
    }
}

//! The rest of a closure that runs again (hole hunt round 73).
//!
//! `let zz = || { let e = &v[0]; h(); print(e); v.push(1) }`, where `h`
//! performs an operation whose clause resumes twice. The second run of the rest
//! reads `e` after the `push`. The check had this only if `zz` made `h`, or if
//! `zz` performed the operation itself.
//!
//! The test makes each combination of the tables. `CLOSURES_RUN_AGAIN_FROM`
//! and `CLOSURES_RUN_AGAIN_COUNT` select some of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes};

/// The items of each program.
const HEAD: &str = "struct L<T> { l: T }
effect Pick { multi fn pick() -> bool }
fn picky() / Pick { if pick() { print(1) } }
fn two(g: fn()) { g() }
";

/// The code that performs the operation.
const PERFORMS: [&str; 2] = ["picky()", "{ if pick() { print(1) } }"];

/// The closure `h`, before the closure `zz` or in it, and its call.
const HELPERS: [(&str, &str, &str); 6] = [
    ("let h = || CODE;", "", "h()"),
    ("", "let h = || CODE;", "h()"),
    ("let mk = || || CODE;", "let h = mk();", "h()"),
    ("let h = || CODE;", "", "two(h)"),
    ("let h = || CODE;", "", "scope { s => h() }"),
    ("let t = L { l: || CODE };", "", "{ let h = t.l; h() }"),
];

/// The body of `zz`: a bad one if the clause resumes twice.
const BAD: [&str; 8] = [
    "let e = &v[0]; CALL; print(e); v.push(1)",
    "let e = &v[0]; CALL; print(e); v.clear()",
    "r = &w[0]; CALL; print(r); w.push(1)",
    "let e = [&v[0]]; CALL; print(e[0]); v = [4]",
    "let e = &v[0]; let y = || print(e); CALL; y(); v.push(1)",
    "let e = &v[0]; for i in 0..2 { CALL }; print(e); v.push(1)",
    "let e = &v[0]; if w.len() > 0 { CALL }; print(e); v.push(1)",
    "let e = L { l: &v[0] }; CALL; print(e.l); v.push(1)",
];

/// The same, and clean with two runs of the rest. Only with the run `zz()`: if a
/// callee or a wrapper runs `zz`, the checker refuses them (a known false error,
/// "the copy of the frame that `two` runs").
const CLEAN: [&str; 5] = [
    "CALL; let e = &v[0]; print(e); v.push(1)",
    "let e = &v[0]; CALL; print(e); w.push(1)",
    "let e = &v[0]; print(e); CALL; v.push(1)",
    "let u: Vec<u64> = [1]; CALL; let e = &u[0]; print(e); u.push(1)",
    "let y = || print(v[0]); CALL; y(); v.push(1)",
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
/// the clean ones.
const ALL: usize = PERFORMS.len() * HELPERS.len() * (RUNS.len() * 2 * BAD.len() + CLEAN.len());

/// The program with number `seed`.
fn program(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let code = PERFORMS[take(&mut n, PERFORMS.len())];
    let (outer, inner, call) = HELPERS[take(&mut n, HELPERS.len())];
    let twice = "resume(true); resume(false)";
    let (body, clause, run, bad) = if n < CLEAN.len() {
        (CLEAN[n], twice, RUNS[0], false)
    } else {
        n -= CLEAN.len();
        let run = RUNS[take(&mut n, RUNS.len())];
        let bad = take(&mut n, 2) == 0;
        let clause = if bad { twice } else { "resume(true)" };
        (BAD[n], clause, run, bad)
    };
    let body = body.replace("CALL", call);
    let text = format!("{outer} let zz = || {{ {inner} {body} }}; {run}").replace("CODE", code);
    (
        format!(
            "{HEAD}fn main() {{ let v: Vec<u64> = [1]; let w: Vec<u64> = [1]; let r = &v[0]; \
             handle Pick {{ fn pick() {{ {clause} }} }} in {{ {text} }} }}\n"
        ),
        format!("{}: {clause}: {text}", if bad { "bad" } else { "clean" }),
    )
}

#[test]
fn the_rest_of_a_closure_runs_again() {
    let results = outcomes("CLOSURES_RUN_AGAIN", u64::try_from(ALL).unwrap(), program);
    assert_sound("CLOSURES_RUN_AGAIN", &results);
    for (c, o) in &results {
        let clean = c.kind.starts_with("clean");
        assert_eq!(o.fault.is_some(), !clean, "the oracle: {}", c.kind);
        assert_eq!(o.rejected, !clean, "the checker: {}", c.kind);
    }
}

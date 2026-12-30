//! The reference that an operation gives back, held across a change (hole
//! hunt round 39).
//!
//! `let q = vec(); let e = &q[0]; v.clear(); print(e)`: the clause of `vec`
//! gives a variable of the maker (`resume(&v)`), and the code changes the
//! same variable by its name. The code is in a function, a closure, a clause,
//! a scope, or in a closure that another function runs. The body of a closure
//! gets the reference through a captured capability, so it must know what the
//! clause can give.
//!
//! The test makes each combination of a way to hold the reference, a way to
//! change the variable, and a place of the code. `OPERATION_RESULTS_FROM` and
//! `OPERATION_RESULTS_COUNT` select some of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes};

/// The effects and the callees of each program.
const HEAD: &str = "effect Ea { fn vec() -> &Vec<u64>, fn give(k: fn(&Vec<u64>)) }
effect Eb { fn go(), fn run(k: fn()) }
fn app(f: fn()) { f() }
fn wrap(f: fn()) -> fn() { || f() }
fn mk(q: &Vec<u64>) -> fn() { || q.clear() }
";

/// How the code holds a reference: a name, and the code with `@` for the
/// change.
const HOLDS: [(&str, &str); 8] = [
    ("element", "let q = vec(); let e = &q[0]; @; print(e)"),
    ("own", "let e = &v[0]; @; print(e)"),
    (
        "given",
        "give(|q: &Vec<u64>| { let e = &q[0]; @; print(e) })",
    ),
    ("list", "let q = vec(); let u = [&q[0]]; @; print(u[0])"),
    ("whole", "let q = vec(); let e = || print(q.len()); @; e()"),
    ("tuple", "let q = (&vec()[0], 1); @; print(q.0)"),
    (
        "branch",
        "let q = if n > 0 { vec() } else { &z }; let e = &q[0]; @; print(e)",
    ),
    (
        "loop",
        "let q = &z; for i in 0..2 { let e = &q[0]; @; if i > 0 { print(e) }; q = vec() }",
    ),
];

/// How the code changes the variable: a name, the locals of `main`, and the
/// change. The last one changes another variable.
const CHANGES: [(&str, &str, &str); 7] = [
    ("name", "", "v.clear()"),
    ("reference", "let y = &v; ", "y.clear()"),
    ("operation", "", "vec().clear()"),
    ("callback", "let k = || v.clear(); ", "k()"),
    ("made", "", "let j = mk(&v); j()"),
    ("given", "", "give(|x: &Vec<u64>| x.clear())"),
    (OTHER, "let o = [1]; ", "o.clear()"),
];

/// The change of another variable.
const OTHER: &str = "other";

/// Where the code is: a name, and the text with `@` for the code.
const PLACES: [(&str, &str); 12] = [
    ("body", "@"),
    ("closure", "let c = || { @ }; c()"),
    ("closures", "let c = || { let d = || { @ }; d() }; c()"),
    (
        "clause",
        "handle Eb { fn go() { @; resume(()) } fn run(k) { resume(()) } } in { go() }",
    ),
    (
        "clause in a closure",
        "let c = || { handle Eb { fn go() { @; resume(()) } fn run(k) { resume(()) } } in { go() } }; c()",
    ),
    (
        "closure in a clause",
        "handle Eb { fn go() { let c = || { @ }; c(); resume(()) } fn run(k) { resume(()) } } in { go() }",
    ),
    (
        "closure of an operation",
        "handle Eb { fn go() { resume(()) } fn run(k) { k(); resume(()) } } in { run(|| { @ }) }",
    ),
    ("callback", "app(|| { @ })"),
    ("made closure", "let c = wrap(|| { @ }); c()"),
    (
        "after a resume",
        "handle Eb { fn go() { resume(()); @ } fn run(k) { resume(()) } } in { go() }",
    ),
    (
        "handled body",
        "let c = || { handle Eb { fn go() { resume(()) } fn run(k) { resume(()) } } in { @ } }; c()",
    ),
    ("scope", "let c = || { scope { s => { @ } } }; c()"),
];

/// The program of `seed`: its text, and the names of its three parts.
fn program(seed: u64) -> (String, String) {
    let n = usize::try_from(seed).unwrap();
    let (hold, holds) = HOLDS[n % HOLDS.len()];
    let n = n / HOLDS.len();
    let (change, locals, changes) = CHANGES[n % CHANGES.len()];
    let (place, code) = PLACES[n / CHANGES.len() % PLACES.len()];
    let body = code.replace('@', &holds.replace('@', changes));
    let src = format!(
        "{HEAD}fn main() {{ let v = [4, 5]; let z = [9]; let n = 1; {locals}\
         handle Ea {{ fn vec() {{ resume(&v) }} fn give(k) {{ k(&v); resume(()) }} }} in {{ {body} }} }}\n"
    );
    (src, format!("{hold}, {change}, {place}"))
}

#[test]
fn code_sees_what_a_clause_gives_back() {
    let all = u64::try_from(HOLDS.len() * CHANGES.len() * PLACES.len()).unwrap();
    let results = outcomes("OPERATION_RESULTS", all, program);
    assert_sound("OPERATION_RESULTS", &results);
    // A change of another variable is clean in a closure that `main` runs.
    let refused: Vec<&str> = results
        .iter()
        .filter(|(c, o)| {
            let part = |x: &str| c.kind.split(", ").any(|y| y == x);
            let holds = ["element", "own", "list", "whole", "tuple", "branch"];
            part(OTHER)
                && holds.iter().any(|h| c.kind.starts_with(h))
                && !part("callback")
                && !part("closure of an operation")
                && o.rejected
        })
        .map(|(c, _)| c.kind.as_str())
        .collect();
    assert!(refused.is_empty(), "false errors: {refused:?}");
    let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
    assert!(faults * 3 > results.len(), "{faults} faults");
}

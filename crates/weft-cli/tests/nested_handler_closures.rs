//! Closures of closures that perform through a handler of an outer `handle`,
//! in the body of an inner `handle` (program 532).
//!
//! `handle A { .. } in { handle C { .. } in { let h = || pa(); let z = || h();
//! z() } }`: the closure `z` captures the capability of `A` through an upvar
//! local of the inner handled body. The checker refused such a program (W0708,
//! "a capability that leaves its handler"), because it did not see that the
//! upvar local and its site local hold the same capability.
//!
//! The test makes each combination of the handlers, the effect of the
//! performs, the chain of closures, the run and the place of the run. A run
//! inside the handler of the effect is clean. A run after that handler is bad
//! (W0313). `NESTED_HANDLER_CLOSURES_FROM` and `NESTED_HANDLER_CLOSURES_COUNT`
//! select some of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes};

/// The items of each program.
const HEAD: &str = "effect A { fn a() }
effect C { fn c() }
struct H { f: fn() }
fn noop() {}
fn pa() / A { a() }
fn pc() / C { c() }
fn run1(f: fn()) { f() }
";

/// The handlers, from the outer one to the inner one: the effect of each
/// one and its clause.
const HANDLERS: [(&str, &[(&str, &str)]); 4] = [
    (
        "A, C",
        &[
            ("A", "fn a() { resume(()) }"),
            ("C", "fn c() { resume(()) }"),
        ],
    ),
    (
        "C, A, A",
        &[
            ("C", "fn c() { resume(()) }"),
            ("A", "fn a() { resume(()) }"),
            ("A", "fn a() { print(1); resume(()) }"),
        ],
    ),
    (
        "A, C, Fail",
        &[
            ("A", "fn a() { resume(()) }"),
            ("C", "fn c() { resume(()) }"),
            ("Fail", "fn fail(m) { () }"),
        ],
    ),
    (
        "C, A",
        &[
            ("C", "fn c() { resume(()) }"),
            ("A", "fn a() { resume(()) }"),
        ],
    ),
];

/// The effects of the performs: the effect and the function that performs it.
const PERFORMS: [(&str, &str); 2] = [("A", "pa"), ("C", "pc")];

/// The chains of closures: `P` is the function that performs. The last
/// closure is `top`.
const CHAINS: [(&str, &str); 4] = [
    ("two", "let h = || P(); let top = || h()"),
    ("three", "let h = || P(); let z = || h(); let top = || z()"),
    ("maker", "let m = || || P(); let h = m(); let top = || h()"),
    ("block", "let h = || P(); let top = || { let q = h; q() }"),
];

/// The runs of the closure `F`.
const RUNS: [(&str, &str); 3] = [
    ("call", "F()"),
    ("function", "run1(F)"),
    ("local", "{ let g = F; g() }"),
];

/// The place of the run: in the inner body, after the inner `handle`, or
/// after all of them.
const PLACES: [&str; 3] = ["inner", "after inner", "after all"];

/// Takes the next part of a program number.
const fn take(n: &mut usize, len: usize) -> usize {
    let part = *n % len;
    *n /= len;
    part
}

/// The program with number `seed`.
fn program(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (handlers, hs) = HANDLERS[take(&mut n, HANDLERS.len())];
    let (effect, perform) = PERFORMS[take(&mut n, PERFORMS.len())];
    let (chain, code) = CHAINS[take(&mut n, CHAINS.len())];
    let (run, call) = RUNS[take(&mut n, RUNS.len())];
    let place = take(&mut n, PLACES.len());
    let chain_code = code.replace('P', perform);
    let later = format!("let x = k.f\n{}", call.replace('F', "x"));
    let holder = "let k = H { f: noop }";
    // The index of the handler that serves the performs: the inner handler
    // of the effect.
    let Some(serves) = hs.iter().rposition(|(e, _)| *e == effect) else {
        unreachable!("each set of handlers has each effect")
    };
    let inner = hs.len() - 1;
    let mut body = if place == 0 {
        format!("{chain_code}\n{}", call.replace('F', "top"))
    } else {
        format!("{chain_code}\nk.f = top")
    };
    for (i, (e, clause)) in hs.iter().enumerate().rev() {
        body = format!("handle {e} {{ {clause} }} in {{\n{body}\n}}");
        // The holder `k` is in the body of the run: a holder outside a
        // handler keeps the closure after the handler (W0313).
        if place == 1 && i == inner {
            body = format!("{holder}\n{body}\n{later}");
        }
        if place == 2 && i == 0 {
            body = format!("{holder}\n{body}\n{later}");
        }
    }
    let clean = match place {
        0 => true,
        1 => serves < inner,
        _ => false,
    };
    (
        format!("{HEAD}fn main() {{\n{body}\n}}\n"),
        format!(
            "{}, {handlers}, {effect}, {chain}, {run}, {}",
            if clean { "clean" } else { "bad" },
            PLACES[place]
        ),
    )
}

#[test]
fn a_closure_of_a_closure_keeps_the_handler_of_an_outer_handle() {
    let all = HANDLERS.len() * PERFORMS.len() * CHAINS.len() * RUNS.len() * PLACES.len();
    let results = outcomes(
        "NESTED_HANDLER_CLOSURES",
        u64::try_from(all).unwrap(),
        program,
    );
    assert_sound("NESTED_HANDLER_CLOSURES", &results);
    // The oracle does not fault on each bad program: a handler of the same
    // effect outside can serve the perform at the run (`C, A, A`).
    for (c, o) in &results {
        let clean = c.kind.starts_with("clean");
        if clean {
            assert!(o.fault.is_none(), "the oracle: {}", c.kind);
        }
        assert_eq!(o.rejected, !clean, "the checker: {}\n{}", c.kind, o.text);
    }
}

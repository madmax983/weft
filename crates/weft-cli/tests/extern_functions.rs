//! An extern function against a function with a body (hole hunt round 56).
//!
//! `extern fn h(f: fn(&Vec<u64>), g: fn() -> &Vec<u64>)`: foreign code can
//! read what `g` gives back, and give it to `f`. The interpreter has no body
//! for it, so it finds no fault. Each test program has a twin: the same
//! signature with a body that it allows. If the twin has a fault, the checker
//! must refuse the program with the extern function.
//!
//! A change must be in the row of the extern function: `mut(a)` for a
//! parameter, and `mut(f)` for what the function value `f` gives back.
//!
//! The test makes each combination of the parts. `EXTERN_FROM` and
//! `EXTERN_COUNT` (and `EXTERN_BODY_...`) select some of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::outcomes;

/// A signature, and a body that it allows, with the calls.
type Function = (&'static str, &'static str, &'static [&'static str]);

/// The functions `h`. A call uses the list `x`.
const FUNCTIONS: [Function; 14] = [
    (
        "fn h(a: &Vec<&u64>, b: &u64) / mut(a)",
        "a.push(b)",
        &["h(&m, &x[0])", "h(&m, &v[0])"],
    ),
    (
        "fn h(a: &Vec<u64>) / mut(a)",
        "a.clear(); a.push(1)",
        &["h(&x)", "h(y)", "h(&v)"],
    ),
    (
        "fn h(f: fn())",
        "f(); f()",
        &["h(|| m.push(&x[0]))", "h(|| x.clear())"],
    ),
    (
        "fn h(f: fn(&Vec<u64>), a: &Vec<u64>)",
        "f(a)",
        &["h(|q| m.push(&q[0]), &x)", "h(|q| q.clear(), &x)"],
    ),
    (
        "fn h(l: &Vec<fn()>, f: fn()) / mut(l)",
        "l[0] = f",
        &["h(&l, || print(x[0]))", "h(&l, || x.clear())"],
    ),
    (
        "fn h(f: fn() -> &Vec<u64>)",
        "print(f().len())",
        &["h(|| &x)", "h(|| y)"],
    ),
    (
        "fn h(f: fn() -> &Vec<u64>) / mut(f)",
        "f().clear()",
        &["h(|| &x)", "h(|| y)", "{ let g = || &x; h(g) }"],
    ),
    (
        "fn h(f: fn(&Vec<u64>), g: fn() -> &Vec<u64>)",
        "f(g())",
        &[
            "h(|q| q.clear(), || &x)",
            "h(|q| m.push(&q[0]), || &x)",
            "h(|q| q.clear(), || y)",
        ],
    ),
    (
        "fn h(f: fn(&u64), g: fn() -> &u64)",
        "f(g())",
        &["h(|q| m.push(q), || &x[0])", "h(|q| print(q), || &x[0])"],
    ),
    (
        "fn h(a: &Vec<&u64>, f: fn() -> &u64) / mut(a)",
        "a.push(f())",
        &["h(&m, || &x[0])", "{ let r = &x[0]; h(&m, || r) }"],
    ),
    (
        "fn h<T>(a: &Vec<T>, b: T) / mut(a)",
        "a.push(b)",
        &["h(&m, &x[0])", "{ let r = &x[0]; h(&l, || print(r)) }"],
    ),
    (
        "fn h<T>(f: fn(T), a: T)",
        "f(a)",
        &[
            "h(|q: &u64| m.push(q), &x[0])",
            "h(|q: &Vec<u64>| q.clear(), &x)",
        ],
    ),
    (
        "fn h(f: fn(), g: fn())",
        "f(); g()",
        &["h(|| m.push(&x[0]), || x.clear())"],
    ),
    (
        "fn h(f: fn(fn()), g: fn())",
        "f(g)",
        &["h(|c| l.push(c), || print(x[0]))"],
    ),
];

/// The code around the call `C`.
const PLACES: [(&str, &str); 6] = [
    ("same body", "C"),
    ("closure", "{ let g0 = || { C; () }; g0() }"),
    (
        "in a task",
        "scope { s => { s.spawn(|| { C; () }); x[0] = 4 } }",
    ),
    (
        "next to a task",
        "scope { s => { s.spawn(|| { print(x[0]) }); C; () } }",
    ),
    ("reference", "{ let p = &x[0]; C; print(p) }"),
    ("clause", "handle E { fn e() { C; resume(()) } } in e()"),
];

/// The code after it: `U` uses the variables.
const AFTER: [(&str, &str); 3] = [
    ("nothing", "()"),
    ("cleared list", "x.clear(); U"),
    ("task", "scope { s => { s.spawn(|| { U }); x[0] = 3 } }"),
];

/// Takes the next part of a program number.
const fn take(n: &mut usize, len: usize) -> usize {
    let part = *n % len;
    *n /= len;
    part
}

/// The number of programs.
fn count() -> usize {
    let calls: usize = FUNCTIONS.iter().map(|f| f.2.len()).sum();
    calls * PLACES.len() * AFTER.len()
}

/// The program with number `seed`: with the body, or with `extern`.
fn program(seed: u64, body: bool) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (place, around) = PLACES[take(&mut n, PLACES.len())];
    let (after, rest) = AFTER[take(&mut n, AFTER.len())];
    let mut calls = FUNCTIONS
        .iter()
        .flat_map(|f| f.2.iter().map(move |c| (f.0, f.1, *c)));
    let (sig, code, call) = calls.nth(n).unwrap();
    let item = if body {
        format!("{sig} {{ {code} }}")
    } else {
        format!("extern {sig}")
    };
    let used = "for r in 0..m.len() { print(m[r]) }; { let q = l[0]; q() }";
    let start = "let v: Vec<u64> = [1]; let x: Vec<u64> = [3]; let y = &x; \
                 let m: Vec<&u64> = [&v[0]]; let l: Vec<fn()> = [|| ()];";
    let around = around.replacen('C', call, 1);
    let rest = rest.replacen('U', used, 1);
    (
        format!("effect E {{ fn e() }}\n{item}\nfn main() {{ {start} {around}; {rest} }}\n"),
        format!("{sig}: {call}, {place}, {after}"),
    )
}

#[test]
fn an_extern_function_does_what_its_signature_allows() {
    let all = u64::try_from(count()).unwrap();
    let twins = outcomes("EXTERN_BODY", all, |s| program(s, true));
    let externs = outcomes("EXTERN", all, |s| program(s, false));
    let mut faults = 0;
    let mut bad = Vec::new();
    for ((case, twin), (_, ext)) in twins.iter().zip(&externs) {
        assert!(
            !ext.text.contains("W00") && !ext.text.contains("W01"),
            "{}\n{}",
            case.src,
            ext.text
        );
        if let Some(e) = &twin.fault {
            faults += 1;
            if !ext.rejected {
                bad.push(format!("{}: {e}", case.kind));
            }
        }
    }
    assert!(
        bad.is_empty(),
        "the twin has a fault: {} {bad:#?}",
        bad.len()
    );
    assert!(faults * 3 > twins.len(), "{faults} of {}", twins.len());
    let clean = externs.iter().filter(|(_, o)| !o.rejected).count();
    assert!(clean * 6 > externs.len(), "{clean} of {}", externs.len());
}

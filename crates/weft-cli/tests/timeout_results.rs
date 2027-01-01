//! The result of `with_timeout` is the result of its block (hole hunt round
//! 60).
//!
//! `let y = with_timeout(5.ms, || &w[0]); w.clear(); print(y)`: the summary of
//! the intrinsic had no result part, so `y` had no places and the program was
//! accepted.
//!
//! The test makes each combination of a value, a form of the call, an order of
//! the change and the read, and a changed list. It also compares `with_timeout`
//! with `fn id<T>(f: fn() -> T) -> T { f() }`: the two get the same verdict.
//! `TIMEOUT_RESULTS_FROM` and `TIMEOUT_RESULTS_COUNT` select some of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes};

/// The items of each program.
const HEAD: &str = "effect E { fn e(k: u64) }
struct J { run: fn() }
struct K<T> { r: T, n: u64 }
fn wrap(f: fn()) -> fn() { || f() }
fn id<T>(f: fn() -> T) -> T { f() }
";

/// A value that points into `w`, and a read of the result `y`.
const VALUES: [(&str, &str, &str); 14] = [
    ("reference", "&w[0]", "print(y)"),
    ("list", "&w", "print(y[0])"),
    ("struct", "K { r: &w[0], n: 1 }", "print(y.r)"),
    ("tuple", "(&w[0], 1)", "print(y.0)"),
    (
        "option",
        "Some(&w[0])",
        "match y { Some(q) => print(q), None => () }",
    ),
    ("list of references", "[&w[0]]", "print(y[0])"),
    ("slice", "w.split_at(1).0", "print(y[0])"),
    ("box", "Box.new(K { r: &w[0], n: 1 })", "print(y.r)"),
    ("function", "|| print(w[0])", "y()"),
    (
        "list of functions",
        "[|| print(w[0])]",
        "{ let g = y[0]; g() }",
    ),
    (
        "function in a struct",
        "J { run: || print(w[0]) }",
        "{ let g = y.run; g() }",
    ),
    ("function to a reference", "|| &w[0]", "print(y())"),
    ("function around a function", "wrap(|| print(w[0]))", "y()"),
    (
        "function of a function",
        "|| || print(w[0])",
        "{ let g = y(); g() }",
    ),
];

/// The form of the call: `T(` is the function, `V` is the value.
const FORMS: [(&str, &str); 5] = [
    ("direct", "T(|| V)"),
    ("stored", "{ let g = || V; T(g) }"),
    ("nested", "T(|| T(|| V))"),
    ("local", "T(|| { let q = V; q })"),
    ("in a branch", "T(|| if n > 0 { V } else { V })"),
];

/// The order: `X` is the call, `C` the change, `R` the read.
const ORDERS: [(&str, &str); 6] = [
    ("sequence", "let y = X; C; R"),
    ("closure", "let y = X; let g = || { C; () }; g(); R"),
    ("in a closure", "let g = || { let y = X; C; R }; g()"),
    (
        "task",
        "let y = X; scope { s => { s.spawn(|| { C; () }); R } }",
    ),
    (
        "clause",
        "let y = X; handle E { fn e(k) { C; resume(()) } } in { e(1); R }",
    ),
    ("block of another call", "let y = X; T(|| { C; () }); R"),
];

/// The change of a list. With `x`, each program is clean.
const CHANGES: [&str; 2] = ["w.clear()", "x.clear()"];

/// Takes the next part of a program number.
const fn take(n: &mut usize, len: usize) -> usize {
    let part = *n % len;
    *n /= len;
    part
}

/// The program with number `seed`. The last part of the number is the called
/// function.
fn program(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (value, make, read) = VALUES[take(&mut n, VALUES.len())];
    let (form, call) = FORMS[take(&mut n, FORMS.len())];
    let (order, code) = ORDERS[take(&mut n, ORDERS.len())];
    let change = CHANGES[take(&mut n, CHANGES.len())];
    let callee = ["with_timeout(5.ms, ", "id("][take(&mut n, 2)];
    let body = code
        .replace('X', "@call@")
        .replace('C', change)
        .replace('R', read)
        .replace("@call@", &call.replace('V', make))
        .replace("T(", callee);
    let start = "let n = 1; let w: Vec<u64> = [1, 2]; let x: Vec<u64> = [3];";
    (
        format!(
            "{HEAD}fn main() {{ {start} handle Fail {{ fn fail(m) {{ () }} }} in {{ {body}; () }}; print(n) }}\n"
        ),
        format!("{change}, {order}, {value}, {form}, {callee}"),
    )
}

#[test]
fn the_result_of_a_timeout_is_the_result_of_the_block() {
    let one = VALUES.len() * FORMS.len() * ORDERS.len() * CHANGES.len();
    let results = outcomes("TIMEOUT_RESULTS", u64::try_from(2 * one).unwrap(), program);
    assert_sound("TIMEOUT_RESULTS", &results);
    let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
    assert!(faults * 4 > results.len(), "{faults} of {}", results.len());
    for (c, o) in results.iter().filter(|(c, _)| c.kind.starts_with("x.")) {
        assert!(!o.rejected, "a clean program is refused: {}", c.kind);
    }
    // The two functions get the same verdict.
    if results.len() == 2 * one {
        let (timeout, twin) = results.split_at(one);
        for ((c, a), (_, b)) in timeout.iter().zip(twin) {
            assert_eq!(a.rejected, b.rejected, "{}", c.kind);
        }
    }
}

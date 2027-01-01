//! Code changes a list and then takes a reference into it out of a value that
//! had it before (hole hunt round 62).
//!
//! `let h = &k; let f = |w: &Vec<u64>| { w.push(1); h.r }; let y = f(&v);
//! print(y)` with `k.r` in `v`: the checker counted a read through `h.r` after
//! the change as a use, but not a copy of `h.r`. The same for `fn f(k: &K) {
//! k.v.push(1); k.r }`.
//!
//! The test makes each combination of a way to have the two values, a value
//! that holds the reference, a change, a use of the reference and an order. If
//! the reference points into another list, the program is clean. `KEPT_COPIES_FROM`
//! and `KEPT_COPIES_COUNT` select some of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes};

/// The items of each program.
const HEAD: &str = "effect G { fn g() }
struct H<T> { r: T, n: u64 }
struct K<V, T> { w: V, h: T }
fn grow(a: &Vec<u64>) { a.push(9) }
";

/// The value that holds the reference `$` (`t`), its type, and the reference in
/// the value `@`.
const HOLDERS: [(&str, &str, &str, &str); 5] = [
    ("struct", "H { r: $, n: 1 }", "H<&u64>", "@.r"),
    ("list", "[$]", "Vec<&u64>", "@[0]"),
    ("tuple", "($, 1)", "(&u64, u64)", "@.0"),
    ("nested", "H { r: [$], n: 1 }", "H<Vec<&u64>>", "@.r[0]"),
    (
        "option",
        "Some($)",
        "Option<&u64>",
        "(match @ { Some(q) => q, None => &o[0] })",
    ),
];

/// How the code gets the list `w` and the holder `h`, or a value `k` with the
/// two. `T` is the type of the holder, `B` the code. It gives the reference `y`.
const WAYS: [(&str, &str); 8] = [
    (
        "parameter and capture",
        "let h = &t; let f = |w: &Vec<u64>| { B }; let y = f(&v)",
    ),
    (
        "two captures",
        "let h = &t; let w = &v; let f = || { B }; let y = f()",
    ),
    (
        "two parameters",
        "let f = |w: &Vec<u64>, h: &T| { B }; let y = f(&v, &t)",
    ),
    (
        "one parameter",
        "let f = |k: &K<&Vec<u64>, &T>| { B }; let y = f(&K { w: &v, h: &t })",
    ),
    (
        "one capture",
        "let p = K { w: &v, h: &t }; let k = &p; let f = || { B }; let y = f()",
    ),
    (
        "maker",
        "let m = |w: &Vec<u64>| { let h = &t; || { B } }; let f = m(&v); let y = f()",
    ),
    (
        "inner closure",
        "let h = &t; let f = |w: &Vec<u64>| { let g = || { B }; g() }; let y = f(&v)",
    ),
    (
        "clause",
        "let h = &t; let y = &o[0]; let w = &v; handle G { fn g() { y = { B }; resume(()) } } in { g() }",
    ),
];

/// The change of the list `#`.
const CHANGES: [(&str, &str); 4] = [
    ("push", "#.push(1)"),
    ("callee", "grow(#)"),
    ("clear", "#.clear(); #.push(1)"),
    ("branch", "if #.len() > 0 { #.push(1) }"),
];

/// The code with the change `C` and the reference `R` in the holder. The value
/// is a reference.
const USES: [(&str, &str); 5] = [
    ("result", "C; R"),
    ("local", "C; let z = R; z"),
    ("holder", "C; let z = H { r: R, n: 2 }; z.r"),
    ("choice", "C; if o.len() > 3 { &o[0] } else { R }"),
    ("before", "let z = R; C; z"),
];

/// Takes the next part of a program number.
const fn take(n: &mut usize, len: usize) -> usize {
    let part = *n % len;
    *n /= len;
    part
}

/// The program with number `seed`.
fn program(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (way, code) = WAYS[take(&mut n, WAYS.len())];
    let (holder, value, ty, read) = HOLDERS[take(&mut n, HOLDERS.len())];
    let (change, run) = CHANGES[take(&mut n, CHANGES.len())];
    let (usage, body) = USES[take(&mut n, USES.len())];
    let list = ["v", "x"][take(&mut n, 2)];
    let value = value.replace('$', &format!("&{list}[0]"));
    let body = body.replace('C', run).replace('R', read);
    let one = way.starts_with("one");
    let body = body.replace('#', if one { "k.w" } else { "w" });
    let body = body.replace('@', if one { "k.h" } else { "h" });
    let code = code.replace("T|", &format!("{ty}|"));
    let code = code.replace("&T>", &format!("&{ty}>")).replace('B', &body);
    (
        format!(
            "{HEAD}fn main() {{ let v: Vec<u64> = [1]; let x: Vec<u64> = [2]; \
             let o: Vec<u64> = [3]; let t = {value}; {code}; print(y) }}\n"
        ),
        format!("{list}, {usage}, {way}, {holder}, {change}"),
    )
}

#[test]
fn a_copy_of_an_old_reference_after_a_change_is_a_use_of_it() {
    let all = WAYS.len() * HOLDERS.len() * CHANGES.len() * USES.len() * 2;
    let results = outcomes("KEPT_COPIES", u64::try_from(all).unwrap(), program);
    assert_sound("KEPT_COPIES", &results);
    for (c, o) in &results {
        let clean = c.kind.starts_with('x');
        assert_eq!(o.fault.is_some(), !clean, "the oracle: {}", c.kind);
        // The places behind one value have one root: a variable that has the
        // reference across the change is an error in each case.
        let coarse = c.kind.contains("before, one");
        assert_eq!(o.rejected, !clean || coarse, "the checker: {}", c.kind);
    }
}

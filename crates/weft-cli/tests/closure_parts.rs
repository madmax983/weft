//! A closure gives a captured variable a new value, and stores into a part of
//! it (hole hunt round 57).
//!
//! `|| { h = H { r: &v[0] }; h.r = &w[0] }`: after the call, `h.r` points into
//! `w`. The facts had only the new value. The store can also come before the
//! new value, and then it is lost.
//!
//! The test makes each combination of a variable, two or three changes, the
//! place of the closure and a use of the variable. `CLOSURE_PARTS_FROM` and
//! `CLOSURE_PARTS_COUNT` select some of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes};

/// The types and the callees of each program.
const HEAD: &str = "effect E { fn e(k: u64) }
struct H<T> { r: T, n: u64 }
struct J { f: fn(), n: u64 }
fn wrap(f: fn()) -> fn() { || f() }
fn app(f: fn()) { f() }
";

/// A captured variable: its name, its declaration, a new value, a store of a
/// reference into `@` in a part, and a read of that part.
const HOLDERS: [(&str, &str, &str, &str, &str); 7] = [
    (
        "field",
        "let h = H { r: &v[0], n: 1 };",
        "h = H { r: &v[0], n: 2 }",
        "h.r = &@[0]",
        "print(h.r)",
    ),
    (
        "nested field",
        "let h = H { r: H { r: &v[0], n: 1 }, n: 1 };",
        "h = H { r: H { r: &v[0], n: 1 }, n: 2 }",
        "h.r.r = &@[0]",
        "print(h.r.r)",
    ),
    (
        "struct in a field",
        "let h = H { r: H { r: &v[0], n: 1 }, n: 1 };",
        "h = H { r: H { r: &v[0], n: 1 }, n: 2 }",
        "h.r = H { r: &@[0], n: 3 }",
        "print(h.r.r)",
    ),
    (
        "tuple",
        "let h = (&v[0], 1);",
        "h = (&v[0], 2)",
        "h.0 = &@[0]",
        "print(h.0)",
    ),
    (
        "element",
        "let h = [&v[0]];",
        "h = [&v[0]]",
        "h[0] = &@[0]",
        "print(h[0])",
    ),
    (
        "field with a list",
        "let h = H { r: [&v[0]], n: 1 };",
        "h = H { r: [&v[0]], n: 1 }",
        "h.r[0] = &@[0]",
        "print(h.r[0])",
    ),
    (
        "field with a function",
        "let h = J { f: || (), n: 1 };",
        "h = J { f: || print(v[0]), n: 2 }",
        "h.f = || print(@[0])",
        "{ let f = h.f; f() }",
    ),
];

/// The changes in the closure: `N` is a new value, `W` a store of a reference
/// into `w`, and `V` a store of a reference into `v`.
const CHANGES: [&str; 14] = [
    "N; W",
    "N; if n > 0 { W }",
    "if n > 5 { W }; N",
    "W; N",
    "W; if n > 5 { N }",
    "N; W; N",
    "N; W; V",
    "W; N; V",
    "N; { let q = || { W; () }; q() }",
    "{ let q = || { W; () }; q() }; N",
    "N; { let q = &h; W; print(1) }",
    "for i in 0..2 { N; W }",
    "for i in 0..2 { W; N }",
    "N; app(|| { W; () })",
];

/// Where the closure with the changes `C` runs.
const PLACES: [(&str, &str); 6] = [
    ("closure", "let g = || { C; () }; g()"),
    ("two runs", "let g = || { C; () }; g(); g()"),
    ("made closure", "let g = wrap(|| { C; () }); g()"),
    ("argument", "app(|| { C; () })"),
    (
        "clause",
        "handle E { fn e(k) { let g = || { C; () }; g(); resume(()) } } in e(1)",
    ),
    (
        "handled code",
        "let g = || { C; () }; handle E { fn e(k) { resume(()) } } in { e(1); g() }",
    ),
];

/// The use of the variable: `R` reads the part.
const USES: [(&str, &str); 3] = [
    ("race", "scope { s => { s.spawn(|| { w[0] = 5; () }); R } }"),
    ("task", "scope { s => { s.spawn(|| { R; () }); w[0] = 5 } }"),
    ("new list", "w = [7]; R"),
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
    let (holder, decl, new, store, read) = HOLDERS[take(&mut n, HOLDERS.len())];
    let changes = CHANGES[take(&mut n, CHANGES.len())];
    let (at, place) = PLACES[take(&mut n, PLACES.len())];
    let (how, uses) = USES[take(&mut n, USES.len())];
    let code = changes
        .replace('W', "<w>")
        .replace('V', "<v>")
        .replace('N', new)
        .replace("<w>", &store.replace('@', "w"))
        .replace("<v>", &store.replace('@', "v"));
    let run = place.replacen('C', &code, 1);
    let end = uses.replacen('R', read, 1);
    let start = "let n = 1; let v: Vec<u64> = [1]; let w: Vec<u64> = [3];";
    (
        format!("{HEAD}fn main() {{ {start} {decl} {run}; {end}; print(n) }}\n"),
        format!("{holder}, {how}, {at}, {changes}"),
    )
}

#[test]
fn a_store_into_a_part_after_a_new_value_is_in_the_facts() {
    let all = HOLDERS.len() * CHANGES.len() * PLACES.len() * USES.len();
    let results = outcomes("CLOSURE_PARTS", u64::try_from(all).unwrap(), program);
    assert_sound("CLOSURE_PARTS", &results);
    let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
    assert!(faults * 3 > results.len(), "{faults} of {}", results.len());
    // The new value comes last: the store before it is lost. (For a new list
    // in `w`, the one version of the variable has both places: W0301.)
    let clean = |kind: &str| kind.contains(", race, closure, ") && kind.ends_with(", W; N");
    let clean: Vec<_> = results.iter().filter(|(c, _)| clean(&c.kind)).collect();
    assert_eq!(clean.len(), HOLDERS.len());
    for (c, o) in clean {
        assert!(!o.rejected, "a clean program is refused: {}", c.kind);
    }
}

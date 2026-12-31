//! Closures that the body of a `scope` or a `handle` makes, and that run after
//! the end of a variable that they captured (hole hunt round 67).
//!
//! `{ let q = &n; scope { s => h.f = (|| print(q)) } }; let x = h.f; x()`: the
//! closure keeps the last value of `q`. The checker kept it only if the body of
//! `q` made the closure, so the run of `x` had no read of `n`.
//!
//! The test makes each combination of a body that makes the closure, a block
//! that has the variable, a closure and a type of the target. If the code after
//! the block uses another target, the program is clean. `INNER_MAKERS_FROM` and
//! `INNER_MAKERS_COUNT` select some of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes};

/// The items of each program.
const HEAD: &str = "struct H { f: fn() }
fn noop() {}
fn one(f: fn()) { f() }
";

/// The body that makes the closure: `STORE` stores it.
const MAKERS: [(&str, &str); 7] = [
    ("block", "STORE"),
    ("scope", "scope { s => STORE }"),
    ("two scopes", "scope { s => scope { t => STORE } }"),
    ("handle", "handle Fail { fn fail(m) { () } } in { STORE }"),
    (
        "handle in scope",
        "scope { s => handle Fail { fn fail(m) { () } } in { STORE } }",
    ),
    ("closure in scope", "scope { s => one(|| { STORE; () }) }"),
    ("scope in closure", "one(|| { scope { s => STORE }; () })"),
];

/// The block that has the variable `q`: `$` is the reference, `MAKER` the body.
const BLOCKS: [(&str, &str); 6] = [
    ("block", "{ let q = $; MAKER }"),
    ("branch", "if o > 0 { let q = $; MAKER }"),
    ("loop", "for i in 0..2 { let q = $; MAKER }"),
    (
        "match",
        "match Some($) { Some(q) => { MAKER }, None => () }",
    ),
    ("tuple", "{ let (q, z) = ($, 1); MAKER }"),
    ("scope", "scope { u => { let q = $; MAKER } }"),
];

/// How the closure is stored: `CODE` is its code.
const STORES: [(&str, &str); 3] = [
    ("direct", "h.f = (|| CODE)"),
    ("local", "{ let g = || CODE; h.f = g }"),
    ("nested", "h.f = (|| { let g = || CODE; g() })"),
];

/// The targets: the code of the closure, and the code that runs `x` with the
/// target (`n` or `v`), whose twin (`o` or `w`) the clean program uses.
const TARGETS: [(&str, &str, &str, &str); 5] = [
    (
        "read, write of a task",
        "n",
        "print(q)",
        "scope { s => { s.spawn(|| { n += 1; () }); x() } }",
    ),
    (
        "write, read of a task",
        "n",
        "{ q += 1; () }",
        "scope { s => { s.spawn(|| { print(n); () }); x() } }",
    ),
    (
        "read of a list, write of a task",
        "v",
        "print(q.len())",
        "scope { s => { s.spawn(|| { v.push(1); () }); x() } }",
    ),
    (
        "change of a list",
        "v",
        "q.push(1)",
        "let r = &v[0]; x(); print(r)",
    ),
    (
        "clear of a list",
        "v",
        "q.clear()",
        "for e in v { x(); print(e) }",
    ),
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
    let (maker, body) = MAKERS[take(&mut n, MAKERS.len())];
    let (block, code) = BLOCKS[take(&mut n, BLOCKS.len())];
    let (store, stored) = STORES[take(&mut n, STORES.len())];
    let (target, name, run, after) = TARGETS[take(&mut n, TARGETS.len())];
    let clean = take(&mut n, 2) == 1;
    let source = match (name, clean) {
        (_, false) => name,
        ("n", true) => "o",
        (_, true) => "w",
    };
    let code = code
        .replace('$', &format!("&{source}"))
        .replace("MAKER", body)
        .replace("STORE", stored)
        .replace("CODE", run);
    (
        format!(
            "{HEAD}fn main() / async {{ let n = 1; let o = 1; let v: Vec<u64> = [1]; \
             let w: Vec<u64> = [2]; let h = H {{ f: noop }}; {code}; let x = h.f; {after} }}\n"
        ),
        format!(
            "{}, {maker}, {block}, {store}, {target}",
            if clean { "clean" } else { "bad" }
        ),
    )
}

#[test]
fn a_closure_of_an_inner_body_keeps_what_its_variables_point_into() {
    let all = MAKERS.len() * BLOCKS.len() * STORES.len() * TARGETS.len() * 2;
    let results = outcomes("INNER_MAKERS", u64::try_from(all).unwrap(), program);
    assert_sound("INNER_MAKERS", &results);
    for (c, o) in &results {
        let clean = c.kind.starts_with("clean");
        assert_eq!(o.fault.is_some(), !clean, "the oracle: {}", c.kind);
        assert_eq!(o.rejected, !clean, "the checker: {}", c.kind);
    }
}

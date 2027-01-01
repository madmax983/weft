//! The values that a run of a closure uses: the values that its captured
//! variables have at the run, and the functions behind the references that it
//! owns (hole hunt round 69).
//!
//! - `let zz = || || print(r); let g = zz(); r = &u[0]; u.clear(); g()`: a
//!   closure made `g`, so the run had no use of the new value of `r`. If the
//!   variable is a function, the run used the old function.
//! - `let l = [&fs]; let g = || first(l); g()`: the closure owns the list, and
//!   the run did not run the functions of `fs`.
//!
//! The test makes each combination of the tables. A clean program uses the list
//! `w` in place of `u`. `CURRENT_VALUES_FROM` and `CURRENT_VALUES_COUNT` select
//! some of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes};

/// The items of each program.
const HEAD: &str = "struct H { f: fn() }
struct L<T> { l: T }
fn noop() {}
fn one(f: fn()) { f() }
fn id(f: fn()) -> fn() { f }
fn first(l: Vec<&Vec<fn()>>) { let g = l[0][0]; g() }
fn field(l: Vec<&H>) { let g = l[0].f; g() }
fn inner(l: Vec<L<&Vec<fn()>>>) { let g = l[0].l[0]; g() }
fn by_ref(l: &Vec<&Vec<fn()>>) { let a = l[0]; let g = a[0]; g() }
";

/// The captured variables: the variable, its new value (`$` is the list), the
/// code of the closure, and if the value is a function that changes the list.
const VARS: [(&str, &str, &str, bool); 8] = [
    ("let r = &v[0]", "r = &$[0]", "print(r)", false),
    ("let h = L { l: &v[0] }", "h.l = &$[0]", "print(h.l)", false),
    (
        "let h = L { l: &v[0] }",
        "h = L { l: &$[0] }",
        "print(h.l)",
        false,
    ),
    ("let t = (&v[0], 1)", "t = (&$[0], 2)", "print(t.0)", false),
    ("let k: fn() = noop", "k = || $.push(1)", "k()", true),
    (
        "let k: fn() = noop",
        "k = || $.push(1)",
        "{ let j = k; j() }",
        true,
    ),
    (
        "let h = H { f: noop }",
        "h.f = || $.push(1)",
        "{ let j = h.f; j() }",
        true,
    ),
    (
        "let l: Vec<fn()> = [noop]",
        "l[0] = || $.push(1)",
        "{ let j = l[0]; j() }",
        true,
    ),
];

/// How the closure `g` is made: `CODE` is its code.
const MAKES: [&str; 8] = [
    "let zz = || || CODE; let g = zz()",
    "let zz = || || || CODE; let y = zz(); let g = y()",
    "let zz = || { let y = || CODE; || y() }; let g = zz()",
    "let zz = || id(|| CODE); let g = zz()",
    "let zz = || H { f: || CODE }; let m = zz(); let g = m.f",
    "let g = { let zz = || || CODE; zz() }",
    "let g: fn() = noop; scope { s => { let zz = || || CODE; g = zz() } }",
    "let g = || CODE",
];

/// How the variable gets its new value.
const CHANGES: [&str; 5] = [
    "NEW",
    "if c { NEW }",
    "scope { s => { NEW } }",
    "let y1 = || { NEW }; y1()",
    "one(|| { NEW })",
];

/// How `g` runs.
const RUNS: [&str; 4] = [
    "g()",
    "one(g)",
    "{ let y2 = || g(); y2() }",
    "scope { s => g() }",
];

/// The values that the closure owns: the value `l`, and the code that runs its
/// function (`$` is the value).
const OWNED: [(&str, &str); 6] = [
    ("let l = [&fs]", "first($)"),
    ("let l = [&fs]", "by_ref(&$)"),
    ("let l = [&fs]", "{ let j = $[0][0]; j() }"),
    ("let t = H { f: fs[0] }; let l = [&t]", "field($)"),
    ("let l = [L { l: &fs }]", "inner($)"),
    ("let l = L { l: [&fs] }", "first($.l)"),
];

/// The closure that owns the value, and its run.
const OWNERS: [(&str, &str); 6] = [
    ("let g = || { let m = l; CODE }", "g()"),
    ("let g = || { let m = l; CODE }", "one(g)"),
    ("let g = || { let m = l; CODE }; let y = || g()", "y()"),
    (
        "let y = || { let n = l; || { let m = n; CODE } }; let g = y()",
        "g()",
    ),
    (
        "let g = || { let m = l; scope { s => { CODE } } }",
        "scope { s => { s.spawn(g); } }",
    ),
    (
        "let g = || { let m = l; let y = || { let n = m; let m = n; CODE }; y() }",
        "g()",
    ),
];

/// Takes the next part of a program number.
const fn take(n: &mut usize, len: usize) -> usize {
    let part = *n % len;
    *n /= len;
    part
}

/// The number of programs with a new value.
const NEW: usize = VARS.len() * MAKES.len() * CHANGES.len() * RUNS.len() * 2;
/// The number of programs with an owned value.
const OWN: usize = OWNED.len() * OWNERS.len() * 2;

/// The body of a program with a new value of a captured variable.
fn new_value(n: &mut usize, list: &str) -> String {
    let (var, new, code, function) = VARS[take(n, VARS.len())];
    let make = MAKES[take(n, MAKES.len())].replace("CODE", code);
    let change = CHANGES[take(n, CHANGES.len())].replace("NEW", &new.replace('$', list));
    let run = RUNS[take(n, RUNS.len())];
    let after = if function {
        format!("let e = &u[0]; {run}; print(e)")
    } else {
        format!("u.clear(); {run}")
    };
    format!("{var}; {make}; {change}; {after}")
}

/// The body of a program with a closure that owns references to functions.
fn owned_value(n: &mut usize, list: &str) -> String {
    let (value, code) = OWNED[take(n, OWNED.len())];
    let (make, run) = OWNERS[take(n, OWNERS.len())];
    let make = make.replace("CODE", &code.replace('$', "m"));
    format!(
        "let fs: Vec<fn()> = [|| {list}.push(1)]; {value}; {make}; \
         let e = &u[0]; {run}; print(e)"
    )
}

/// The program with number `seed`.
fn program(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (name, body) = if n < NEW { ("new", 0) } else { ("owned", NEW) };
    n -= body;
    let clean = take(&mut n, 2) == 1;
    let list = if clean { "w" } else { "u" };
    let body = if name == "new" {
        new_value(&mut n, list)
    } else {
        owned_value(&mut n, list)
    };
    (
        format!(
            "{HEAD}fn main() / async {{ let v: Vec<u64> = [1]; let u: Vec<u64> = [2]; \
             let w: Vec<u64> = [3]; let c = v.len() == 1; {body} }}\n"
        ),
        format!("{}, {name}: {body}", if clean { "clean" } else { "bad" }),
    )
}

#[test]
fn a_run_uses_the_current_values_of_the_captures() {
    let results = outcomes("CURRENT_VALUES", u64::try_from(NEW + OWN).unwrap(), program);
    assert_sound("CURRENT_VALUES", &results);
    for (c, o) in &results {
        let clean = c.kind.starts_with("clean");
        assert_eq!(o.fault.is_some(), !clean, "the oracle: {}", c.kind);
        assert_eq!(o.rejected, !clean, "the checker: {}", c.kind);
    }
}

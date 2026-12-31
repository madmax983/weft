//! References that go through more than one operation, or through an operation
//! and a function value (hole hunt round 40).
//!
//! `let k = || get(); let c = || { let q = k(); v.clear(); print(q) }`: the
//! closure `c` gets the reference of the clause of `get` through a value that
//! it runs. `both(|x| put(x), || &v[0])`: the callee gives the result of one
//! value to another one, and a clause stores it. `fn copy() / E { put(get()) }`:
//! the callee gives the result of one clause to another one.
//!
//! Each test makes each combination of its parts. `OPERATION_CHAINS_FROM`,
//! `OPERATION_CHAINS_COUNT`, `OPERATION_STORES_FROM` and
//! `OPERATION_STORES_COUNT` select some of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes, Case, Outcome};

/// The effects and the callees of each program.
const HEAD: &str = "effect Ea { fn get() -> &u64 }
effect Eb { fn via() -> &u64, fn say(a: &u64) }
effect Ec { fn go() }
effect Ed { fn put(a: &u64), fn keep(k: fn()), fn fst() -> &u64 }
fn app(f: fn()) { f() }
fn wrap(f: fn()) -> fn() { || f() }
fn mk(f: fn() -> &u64) -> fn() -> &u64 { || f() }
fn ho(f: fn(&u64), a: &u64) { f(a) }
fn both(f: fn(&u64), g: fn() -> &u64) { f(g()) }
fn later(f: fn(&u64), g: fn() -> &u64) { let e = g(); f(e) }
fn pass(f: fn(fn(&u64)), g: fn(&u64)) { f(g) }
fn copy() / Ed { put(fst()) }
";

/// A part of a program: a name, and its text.
type Part = (&'static str, &'static str);

/// How the code gets a reference into `v`.
const GIVERS: [Part; 5] = [
    ("operation", "get()"),
    ("callback", "k()"),
    ("made", "{ let j = mk(|| get()); j() }"),
    ("clause", "via()"),
    ("own", "&v[0]"),
];

/// How the code holds the reference `@` across the change `$`.
const HOLDS: [Part; 5] = [
    ("local", "let e = @; $; print(e)"),
    ("closure", "let e = @; let f = || print(e); $; f()"),
    ("list", "let e = [@]; $; print(e[0])"),
    ("say", "let e = @; $; say(e)"),
    ("argument", "ho(|e: &u64| { $; print(e) }, @)"),
];

/// The change. The last one changes another variable.
const CHANGES: [Part; 4] = [
    ("name", "v.clear()"),
    ("reference", "y.clear()"),
    ("callback", "u()"),
    (OTHER, "w.clear()"),
];

/// The change of another variable.
const OTHER: &str = "other";

/// Where the code `@` is.
const PLACES: [Part; 9] = [
    ("body", "@"),
    ("closure", "let c = || { @ }; c()"),
    ("closures", "let c = || { let d = || { @ }; d() }; c()"),
    ("callback", "app(|| { @ })"),
    ("made closure", "let c = wrap(|| { @ }); c()"),
    (
        "clause",
        "handle Ec { fn go() { @; resume(()) } } in { go() }",
    ),
    (
        "after a resume",
        "handle Ec { fn go() { resume(()); @ } } in { go() }",
    ),
    (
        "clause in a closure",
        "let c = || { handle Ec { fn go() { @; resume(()) } } in { go() } }; c()",
    ),
    (
        "handled body",
        "let c = || { handle Ec { fn go() { resume(()) } } in { @ } }; c()",
    ),
];

/// How a reference into `v` goes to the list `l` (or a closure that reads it to
/// the list `m`).
const STORES: [Part; 9] = [
    ("put", "put(&v[0])"),
    ("both", "both(|x: &u64| put(x), || &v[0])"),
    ("later", "later(|x: &u64| put(x), || &v[0])"),
    ("both results", "both(|x: &u64| put(x), || fst())"),
    ("copy", "copy()"),
    ("copies", "app(|| copy())"),
    ("item", "app(copy)"),
    ("pass", "pass(|g: fn(&u64)| g(&v[0]), |x: &u64| put(x))"),
    ("closure", "{ let e = &v[0]; keep(|| print(e)) }"),
];

/// The part number `n % parts.len()` of `parts`; `n` gets the rest.
fn take<const N: usize>(n: &mut usize, parts: &[Part; N]) -> Part {
    let part = parts[*n % N];
    *n /= N;
    part
}

/// The program that holds a reference across a change.
fn held(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (giver, gives) = take(&mut n, &GIVERS);
    let (hold, holds) = take(&mut n, &HOLDS);
    let (change, changes) = take(&mut n, &CHANGES);
    let (place, code) = take(&mut n, &PLACES);
    let body = code.replace('@', &holds.replace('@', gives).replace('$', changes));
    let src = format!(
        "{HEAD}fn main() {{ let v = [4, 5]; let w = [9]; let y = &v; let u = || v.clear(); \
         handle Ea {{ fn get() {{ resume(&v[0]) }} }} in {{ let k = || get(); \
         handle Eb {{ fn via() {{ resume(get()) }} fn say(a) {{ print(a); resume(()) }} }} in {{ {body} }} }} }}\n"
    );
    (src, format!("{giver}, {hold}, {change}, {place}"))
}

/// The program that stores a reference, changes a list and reads the store.
fn stored(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (store, stores) = take(&mut n, &STORES);
    let (change, changes) = take(&mut n, &[("name", "v.clear()"), (OTHER, "w.clear()")]);
    let (place, code) = take(&mut n, &PLACES);
    // The change is in the code or after the handler.
    let (pos, inside) = take(&mut n, &[("inside", "@; $"), ("outside", "@")]);
    let body = code.replace('@', &inside.replace('@', stores).replace('$', changes));
    let after = if pos == "outside" { changes } else { "()" };
    let src = format!(
        "{HEAD}fn main() {{ let v = [4]; let w = [9]; let l: Vec<&u64> = []; let m: Vec<fn()> = []; \
         handle Ed {{ fn put(a) {{ l.push(a); resume(()) }} fn keep(k) {{ m.push(k); resume(()) }} \
         fn fst() {{ resume(&v[0]) }} }} in {{ {body} }}; {after}; \
         for x in l {{ print(x) }}; if m.len() > 0 {{ let g = m[0]; g() }} }}\n"
    );
    (src, format!("{store}, {change}, {place}, {pos}"))
}

/// The kinds of the refused programs with the part `OTHER` that `clean` selects.
/// A program with a construct that the facts do not model (W0708) does not
/// count.
fn refused(results: &[(Case, Outcome)], clean: impl Fn(&[&str]) -> bool) -> Vec<String> {
    results
        .iter()
        .filter(|(c, o)| {
            let parts: Vec<&str> = c.kind.split(", ").collect();
            let modeled = !o.text.contains("W0708");
            o.rejected && modeled && parts.contains(&OTHER) && clean(&parts)
        })
        .map(|(c, _)| c.kind.clone())
        .collect()
}

/// Checks that at least a third of `results` have a fault, so that the test
/// has wrong programs.
fn assert_faults(results: &[(Case, Outcome)]) {
    let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
    assert!(
        faults * 3 > results.len(),
        "{faults} faults of {}",
        results.len()
    );
}

#[test]
fn code_sees_what_a_value_gets_from_a_clause() {
    let all = GIVERS.len() * HOLDS.len() * CHANGES.len() * PLACES.len();
    let results = outcomes("OPERATION_CHAINS", u64::try_from(all).unwrap(), held);
    assert_sound("OPERATION_CHAINS", &results);
    let bad = refused(&results, |p| p[1] != "argument" && p[3] != "callback");
    assert!(bad.is_empty(), "false errors: {bad:?}");
    assert_faults(&results);
}

#[test]
fn a_clause_stores_what_a_callee_gives_it() {
    let all = STORES.len() * 2 * PLACES.len() * 2;
    let results = outcomes("OPERATION_STORES", u64::try_from(all).unwrap(), stored);
    assert_sound("OPERATION_STORES", &results);
    let bad = refused(&results, |p| {
        ["put", "closure", "copy"].contains(&p[0]) && p[2] == "body"
    });
    assert!(bad.is_empty(), "false errors: {bad:?}");
    assert_faults(&results);
}

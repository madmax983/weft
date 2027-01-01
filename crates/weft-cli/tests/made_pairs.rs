//! Two closures that one maker gives back run in one function, and a function
//! runs a closure that a value of a parameter gives back (hole hunt round 61).
//!
//! `let f = mk(&v); let h = mk(&w); let r = &w[0]; co(f, h); print(r)` with `fn
//! mk(a: &Vec<u64>) -> fn() { || a.push(1) }`: the analysis took `f` and `h` for
//! one value, so the call of `co` had the changes of `f` only.
//!
//! The test makes each combination of a maker, a source of the closures, a code
//! that runs them and a list that the reference points into. With the list `x`,
//! each program is clean. `MADE_PAIRS_FROM` and `MADE_PAIRS_COUNT` select some
//! of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes};

/// The items of each program.
const HEAD: &str = "effect G { fn g(a: &Vec<u64>) -> fn() }
struct J { a: fn(), b: fn() }
fn wrap(f: fn()) -> fn() { || f() }
fn one(f: fn()) { f() }
fn both(f: fn(), h: fn()) { f(); h() }
fn deep(f: fn(), h: fn()) { one(|| f()); one(h) }
fn pair(j: &J) { let f = j.a; f(); let h = j.b; h() }
fn each(l: &Vec<fn()>) { for i in 0..l.len() { let g = l[i]; g() } }
fn two(a: &Vec<u64>, b: &Vec<u64>) -> (fn(), fn()) { (mk(a), mk(b)) }
";

/// The body of the maker `mk(a: &Vec<u64>) -> fn()`.
const MAKERS: [(&str, &str); 5] = [
    ("push", "|| a.push(1)"),
    ("clear", "|| a.clear()"),
    ("nested", "{ let g = || a.push(1); || g() }"),
    ("state", "{ let n = 1; || { n += 1; a.push(n) } }"),
    ("reference", "{ let q = a; || q.push(1) }"),
];

/// The two closures `f` and `h`, in the function `up(m: fn(&Vec<u64>) ->
/// fn())`.
const SOURCES: [(&str, &str); 7] = [
    ("maker", "let f = mk(&v); let h = mk(&w);"),
    ("parameter", "let f = mk(&v); let h = m(&w);"),
    ("wrap", "let f = wrap(mk(&v)); let h = wrap(mk(&w));"),
    (
        "literals",
        "let f = wrap(|| v.push(1)); let h = wrap(|| w.push(1));",
    ),
    ("tuple", "let p = two(&v, &w); let f = p.0; let h = p.1;"),
    (
        "list",
        "let l = [mk(&v)]; let k = [mk(&w)]; let f = l[0]; let h = k[0];",
    ),
    ("operation", "let f = g(&v); let h = g(&w);"),
];

/// The code that runs the closures.
const RUNS: [(&str, &str); 9] = [
    ("both", "both(f, h)"),
    ("other order", "both(h, f)"),
    ("deep", "deep(f, h)"),
    ("one", "one(f); one(h)"),
    ("struct", "pair(&J { a: f, b: h })"),
    ("list", "{ let l = [f, h]; each(&l) }"),
    ("closure", "{ let q = || { f(); h() }; one(q) }"),
    ("direct", "f(); h()"),
    (
        "task",
        "scope { s => { s.spawn(|| { one(f); () }) } }; one(h)",
    ),
];

/// The list that the reference points into. No closure changes `x`.
const LISTS: [&str; 3] = ["v", "w", "x"];

/// Takes the next part of a program number.
const fn take(n: &mut usize, len: usize) -> usize {
    let part = *n % len;
    *n /= len;
    part
}

/// The program with number `seed`.
fn program(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (maker, made) = MAKERS[take(&mut n, MAKERS.len())];
    let (source, make) = SOURCES[take(&mut n, SOURCES.len())];
    let (run, code) = RUNS[take(&mut n, RUNS.len())];
    let list = LISTS[take(&mut n, LISTS.len())];
    let code = format!("{make} let r = &{list}[0]; {code}; print(r)");
    let body = if source == "operation" {
        format!("handle G {{ fn g(a) {{ resume(mk(a)) }} }} in {{ {code} }}")
    } else {
        code
    };
    let lists = "let v: Vec<u64> = [1]; let w: Vec<u64> = [2]; let x: Vec<u64> = [3];";
    (
        format!(
            "{HEAD}fn mk(a: &Vec<u64>) -> fn() {{ {made} }}\n\
             fn up(m: fn(&Vec<u64>) -> fn()) {{ {lists} {body} }}\n\
             fn main() {{ up(|a| mk(a)) }}\n"
        ),
        format!("{list}, {source}, {run}, {maker}"),
    )
}

#[test]
fn each_closure_of_a_maker_is_a_value_of_its_own() {
    let all = MAKERS.len() * SOURCES.len() * RUNS.len() * LISTS.len();
    let results = outcomes("MADE_PAIRS", u64::try_from(all).unwrap(), program);
    assert_sound("MADE_PAIRS", &results);
    let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
    assert!(faults * 2 > results.len(), "{faults} of {}", results.len());
    // The closures that `mk` gives back directly: no false error.
    let clean = |k: &str| k.starts_with("x, maker") || k.starts_with("x, wrap");
    for (c, o) in results.iter().filter(|(c, _)| clean(&c.kind)) {
        assert!(!o.rejected, "a clean program is refused: {}", c.kind);
    }
}

//! The handled code uses a local of a clause after the clause ended it or
//! changed it (hole hunt round 42).
//!
//! `handle E { fn e(k) { { let v = [k]; m.push(&v[0]) }; resume(()) } } in {
//! e(1); print(m[0]) }`: the list `m` has a reference to a local of the
//! clause, and the local ends before the `resume`. The clause can also change
//! the local or move it, a later run of the clause can change it through a
//! closure in `m`, and a closure in `m` can run another closure of the clause.
//!
//! A task can run such a closure too, and race with a later run of the clause.
//!
//! The tests make each combination of their parts. `CLAUSE_LEFTOVERS_FROM` and
//! `CLAUSE_LEFTOVERS_COUNT` (and `CLAUSE_LATER_RUNS_...`, `CLAUSE_TASKS_...`,
//! `CLAUSE_INNER_...`) select some of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes};

/// A part of a program: a name, and its text.
type Part = (&'static str, &'static str);

/// The effects, the types and the callees of each program.
const HEAD: &str = "effect E { fn e(k: u64) }
effect F { fn f(k: u64) }
struct S { f: fn(), n: u64 }
struct R { l: Vec<&u64>, n: u64 }
fn app(f: fn()) { f() }
fn wrap(f: fn()) -> fn() { || f() }
fn with(f: fn(&Vec<u64>), v: &Vec<u64>) -> fn() { || f(v) }
fn eat(v: Vec<u64>) { print(v.len()) }
fn clr(v: &Vec<u64>) { v.clear() }
fn yes() -> bool { true }
fn ce() / E { e(1) }
fn putl(m: &Vec<&u64>, r: &u64) { m.push(r) }
fn putf(m: &Vec<fn()>, f: fn()) { m.push(f) }
";

/// A place outside the handler: its variable, the store of a value of the
/// clause and the use by the handled code.
const PLACES: [(&str, &str, &str, &str); 10] = [
    (
        "list",
        "let m: Vec<&u64> = [];",
        "m.push(&v[0])",
        "print(m[0])",
    ),
    (
        "callee",
        "let m: Vec<&u64> = [];",
        "putl(&m, &v[0])",
        "print(m[0])",
    ),
    (
        "closure",
        "let m: Vec<fn()> = [];",
        "m.push(|| print(v[0]))",
        "{ let q = m[0]; q() }",
    ),
    (
        "made closure",
        "let m: Vec<fn()> = [];",
        "m.push(wrap(|| print(v[0])))",
        "{ let q = m[0]; q() }",
    ),
    (
        "option",
        "let m: Option<&u64> = None;",
        "m = Some(&v[0])",
        "match m { Some(q) => print(q), None => () }",
    ),
    (
        "field",
        "let m = S { f: || (), n: 1 };",
        "m.f = || print(v[0])",
        "{ let q = m.f; q() }",
    ),
    (
        "list in a field",
        "let m = R { l: [], n: 1 };",
        "m.l.push(&v[0])",
        "print(m.l[0])",
    ),
    (
        "variable",
        "let y: u64 = 0; let m: &u64 = &y;",
        "m = &v[0]",
        "print(m)",
    ),
    (
        "whole list",
        "let m: Vec<&Vec<u64>> = [];",
        "m.push(&v)",
        "print(m[0][0])",
    ),
    (
        "callback",
        "let m: Vec<&u64> = []; let add = |x: &u64| m.push(x);",
        "add(&v[0])",
        "print(m[0])",
    ),
];

/// The code of the clause before the `resume`: `P` is the store. The local is
/// still there and has its value in the parts with a name that starts with
/// [`CLEAN`].
const CLAUSES: [Part; 18] = [
    ("block", "{ let v: Vec<u64> = [k]; P }"),
    ("if", "if yes() { let v: Vec<u64> = [k]; P }"),
    ("loop", "for i in 0..1 { let v: Vec<u64> = [k]; P }"),
    ("callback", "app(|| { let v: Vec<u64> = [k]; P })"),
    (
        "closure",
        "{ let c = || { let v: Vec<u64> = [k]; P }; c() }",
    ),
    (
        "match",
        "match k { 1 => { let v: Vec<u64> = [k]; P }, _ => () }",
    ),
    ("clear", "let v: Vec<u64> = [k]; P; v.clear()"),
    ("clear in a callee", "let v: Vec<u64> = [k]; P; clr(&v)"),
    (
        "clear in a closure",
        "let v: Vec<u64> = [k]; P; { let c = || v.clear(); c() }",
    ),
    ("moved to a callee", "let v: Vec<u64> = [k]; P; eat(v)"),
    ("new value", "let v: Vec<u64> = [k]; P; v = [3, 4]"),
    (
        "moved to a variable",
        "let v: Vec<u64> = [k]; P; { let u = v; print(u.len()) }",
    ),
    (
        "inner clause",
        "handle F { fn f(j) { let v: Vec<u64> = [k]; P; resume(()) } } in { f(k) }",
    ),
    (
        "inner handled code",
        "handle F { fn f(j) { resume(()) } } in { let v: Vec<u64> = [k]; P; f(k) }",
    ),
    ("scope", "scope { s => { let v: Vec<u64> = [k]; P }; () }"),
    ("clean", "let v: Vec<u64> = [k]; P"),
    (
        "clean, other change",
        "let v: Vec<u64> = [k]; let z = [1]; P; z.clear()",
    ),
    ("clean, outer list", "let v = &w; P"),
];

/// The start of the name of a part with a correct program.
const CLEAN: &str = "clean";

/// The handler with the clause code `C` and the use `U`.
const USES: [Part; 7] = [
    (
        "same body",
        "handle E { fn e(k) { C; resume(()) } } in { e(1); U }",
    ),
    (
        "callee",
        "handle E { fn e(k) { C; resume(()) } } in { ce(); U }",
    ),
    (
        "closure",
        "handle E { fn e(k) { C; resume(()) } } in { let d = || e(1); d(); U }",
    ),
    (
        "callback",
        "handle E { fn e(k) { C; resume(()) } } in { app(|| e(1)); app(|| U) }",
    ),
    (
        "inner clause",
        "handle E { fn e(k) { C; resume(()) } } in { handle F { fn f(j) { e(1); U; resume(()) } } in { f(1) } }",
    ),
    (
        "resume in a closure",
        "handle E { fn e(k) { C; { let c = || resume(()); c() } } } in { e(1); U }",
    ),
    (
        "after the handler",
        "handle E { fn e(k) { C; resume(()) } } in { e(1) }; U",
    ),
];

/// Takes the next part of a program number.
const fn take(n: &mut usize, len: usize) -> usize {
    let part = *n % len;
    *n /= len;
    part
}

/// The program with number `seed` of the first test.
fn leftover(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (place, decl, put, read) = PLACES[take(&mut n, PLACES.len())];
    let (clause, code) = CLAUSES[take(&mut n, CLAUSES.len())];
    let (at, form) = USES[take(&mut n, USES.len())];
    let code = code.replacen('P', put, 1);
    let body = form.replacen('U', read, 1).replacen('C', &code, 1);
    (
        format!("{HEAD}fn main() {{ let w: Vec<u64> = [9]; {decl} {body} }}\n"),
        format!("{place}, {at}, {clause}"),
    )
}

/// A place outside the handler for a function value: its variable, the store
/// of the value `@` and the run.
const FUNCTIONS: [(&str, &str, &str, &str); 9] = [
    (
        "list",
        "let m: Vec<fn()> = [];",
        "m.push(@)",
        "{ let q = m[0]; q() }",
    ),
    ("variable", "let m: fn() = || ();", "m = @", "m()"),
    (
        "field",
        "let m = S { f: || (), n: 1 };",
        "m.f = @",
        "{ let q = m.f; q() }",
    ),
    (
        "option",
        "let m: Option<fn()> = None;",
        "m = Some(@)",
        "match m { Some(q) => q(), None => () }",
    ),
    (
        "callee",
        "let m: Vec<fn()> = [];",
        "putf(&m, @)",
        "{ let q = m[0]; q() }",
    ),
    (
        "callback",
        "let m: Vec<fn()> = [];",
        "{ let add = |f: fn()| m.push(f); add(@) }",
        "app(|| { let q = m[0]; q() })",
    ),
    (
        "nested list",
        "let m: Vec<Vec<fn()>> = [];",
        "m.push([@])",
        "{ let q = m[0][0]; q() }",
    ),
    (
        "last item",
        "let m: Vec<fn()> = [];",
        "m.push(@)",
        "{ let q = m[m.len() - 1]; q() }",
    ),
    (
        "outer closure",
        "let m: fn() = || (); let n = || m();",
        "m = @",
        "n()",
    ),
];

/// The function values. The value does not change the local `v` in the parts
/// with a name that starts with [`CLEAN`].
const VALUES: [Part; 13] = [
    ("clear", "|| v.clear()"),
    ("push", "|| v.push(3)"),
    ("new value", "|| { v = [3] }"),
    ("made closure", "wrap(|| v.clear())"),
    ("made closure with a list", "with(|x| x.clear(), &v)"),
    ("reference in a list", "{ let a = [&v]; || a[0].clear() }"),
    ("reference", "{ let a = &v; || a.clear() }"),
    ("local closure", "{ let a = || v.clear(); || a() }"),
    (
        "changed variable with a reference",
        "{ a0 = &v; || a0.clear() }",
    ),
    (
        "changed variable with a closure",
        "{ c0 = || v.clear(); || c0() }",
    ),
    ("clean, other list", "|| z.clear()"),
    ("clean, read", "|| print(v.len())"),
    ("clean, own list", "{ let y = [1]; || y.clear() }"),
];

/// The code of the first run of the clause: `$` is the store.
const HOLDS: [Part; 7] = [
    ("local", "{ let r = &v[0]; $; resume(()); print(r) }"),
    (
        "resume in a closure",
        "{ let r = &v[0]; $; let c = || { resume(()); print(r) }; c() }",
    ),
    ("element", "{ let r = [&v[0]]; $; resume(()); print(r[0]) }"),
    (
        "closure",
        "{ let r = &v[0]; let d = || print(r); $; resume(()); d() }",
    ),
    ("loop", "{ $; for r in v { resume(()); print(r); break } }"),
    ("outer list", "{ $; p.push(&v[0]); resume(()) }"),
    (
        "outer closure list",
        "{ let r = &v[0]; h.push(|| print(r)); $; resume(()) }",
    ),
];

/// The handlers: `A` is the first run, and `R` runs the value.
/// `D` declares a variable that the value changes, and `U` uses what the first
/// run stored outside the handler.
const LATER: [Part; 4] = [
    (
        "later run",
        "handle E { fn e(k) { let v: Vec<u64> = [k]; let z: Vec<u64> = [k]; D if k == 1 A else { R; resume(()) } } } in { e(1); e(2); U }",
    ),
    (
        "after the resume",
        "handle E { fn e(k) { let v: Vec<u64> = [k]; let z: Vec<u64> = [k]; D match k { 1 => A, _ => { resume(()); R } } } } in { e(1); e(2); U }",
    ),
    (
        "inner clause",
        "handle E { fn e(k) { let v: Vec<u64> = [k]; let z: Vec<u64> = [k]; D A } } in { handle F { fn f(k) { R; resume(()) } } in { e(1); f(1); U } }",
    ),
    (
        "handler in a clause",
        "handle E { fn e(k) { handle F { fn f(j) { let v: Vec<u64> = [k]; let z: Vec<u64> = [k]; D if k == 1 A else { R; resume(()) } } } in { f(k); resume(()) } } } in { e(1); e(2); U }",
    ),
];

/// The program with number `seed` of the second test.
fn later_run(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (place, decl, put, run) = FUNCTIONS[take(&mut n, FUNCTIONS.len())];
    let (value, text) = VALUES[take(&mut n, VALUES.len())];
    let (hold, first) = HOLDS[take(&mut n, HOLDS.len())];
    let (at, form) = LATER[take(&mut n, LATER.len())];
    let first = first.replacen('$', &put.replacen('@', text, 1), 1);
    let (stored, used) = match hold {
        "outer list" => ("let p: Vec<&u64> = [];", "print(p[0])"),
        "outer closure list" => ("let h: Vec<fn()> = [];", "{ let y = h[0]; y() }"),
        _ => ("", "()"),
    };
    let local = match value {
        "changed variable with a reference" => "let a0 = &z;",
        "changed variable with a closure" => "let c0 = || z.clear();",
        _ => "",
    };
    let body = form
        .replacen('R', run, 1)
        .replacen('U', used, 1)
        .replacen('D', local, 1)
        .replacen('A', &first, 1);
    (
        format!("{HEAD}fn main() {{ {stored} {decl} {body} }}\n"),
        format!("{place}, {hold}, {at}, {value}"),
    )
}

/// The variables of a clause: the declaration, a closure that reads the
/// variable and a closure that changes it.
const VARIABLES: [(&str, &str, &str, &str); 8] = [
    ("number", "let a: u64 = k;", "|| print(a)", "|| { a = 2 }"),
    (
        "reference",
        "let a = &z;",
        "|| print(a.len())",
        "|| { a = &w }",
    ),
    (
        "list",
        "let a: Vec<u64> = [k];",
        "|| print(a.len())",
        "|| a.push(1)",
    ),
    (
        "function",
        "let a: fn() = || ();",
        "|| a()",
        "|| { a = || print(1) }",
    ),
    (
        "reference to a list",
        "let a: Vec<u64> = [k]; let b = &a;",
        "|| print(b.len())",
        "|| a.push(1)",
    ),
    (
        "made closure",
        "let a: u64 = k;",
        "wrap(|| print(a))",
        "wrap(|| { a = 2 })",
    ),
    (
        "closure of a closure",
        "let a: u64 = k; let g = || print(a);",
        "|| g()",
        "|| { a = 2 }",
    ),
    (
        CLEAN,
        "let a: u64 = k; let b: u64 = k;",
        "|| print(b)",
        "|| { a = 2 }",
    ),
];

/// The handlers with a task: `D` declares the variable, `P` stores the closure
/// that reads it, `W` is the closure that changes it, and `R` runs the stored
/// closure. The task ends before the read in the parts with a name that
/// starts with [`CLEAN`].
const TASKS: [Part; 10] = [
    (
        "later run",
        "handle E { fn e(k) { D if k == 1 { P; t = W; resume(()) } else { R; resume(()) } } } in { e(1); scope { s => s.spawn(t); e(2) } }",
    ),
    (
        "handled code",
        "handle E { fn e(k) { D P; t = W; resume(()) } } in { e(1); scope { s => s.spawn(t); R } }",
    ),
    (
        "clean, before the handled code",
        "handle E { fn e(k) { D P; t = W; resume(()) } } in { e(1); scope { s => s.spawn(t); () }; R }",
    ),
    (
        "clean, before the later run",
        "handle E { fn e(k) { D if k == 1 { P; t = W; resume(()) } else { R; resume(()) } } } in { e(1); scope { s => s.spawn(t); () }; e(2) }",
    ),
    (
        "task of the clause, later run",
        "scope { s => handle E { fn e(k) { D if k == 1 { P; s.spawn(W); resume(()) } else { R; resume(()) } } } in { e(1); e(2) } }",
    ),
    (
        "task of the clause, handled code",
        "scope { s => handle E { fn e(k) { D P; s.spawn(W); resume(()) } } in { e(1); R } }",
    ),
    (
        "task of the clause, other clause",
        "scope { s => handle F { fn f(k) { R; resume(()) } } in { handle E { fn e(k) { D P; s.spawn(W); resume(()) } } in { e(1); f(1) } } }",
    ),
    (
        "task of a later run",
        "scope { s => handle E { fn e(k) { D if k == 1 { P; t = W; resume(()) } else { s.spawn(t); resume(()) } } } in { e(1); e(2); R } }",
    ),
    (
        "task of another clause",
        "scope { s => handle F { fn f(k) { s.spawn(t); resume(()) } } in { handle E { fn e(k) { D P; t = W; resume(()) } } in { e(1); f(1); R } } }",
    ),
    (
        "task of another clause, its later run",
        "scope { s => handle F { fn f(k) { if k == 1 { s.spawn(t); resume(()) } else { R; resume(()) } } } in { handle E { fn e(k) { D P; t = W; resume(()) } } in { e(1); f(1); f(2) } } }",
    ),
];

/// The program with number `seed` of the third test.
fn task(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (var, local, read, write) = VARIABLES[take(&mut n, VARIABLES.len())];
    let (place, decl, put, run) = FUNCTIONS[take(&mut n, 3)];
    let (at, form) = TASKS[take(&mut n, TASKS.len())];
    let body = form
        .replacen('R', run, 1)
        .replacen('W', write, 1)
        .replacen('P', &put.replacen('@', read, 1), 1)
        .replacen('D', local, 1);
    let start = "let w: Vec<u64> = [1]; let z: Vec<u64> = [2]; let t: fn() = || ();";
    (
        format!("{HEAD}fn main() {{ {start} {decl} {body} }}\n"),
        format!("{place}, {at}, {var}"),
    )
}

/// The code of a clause that runs the store `P` in a closure (hole hunt round
/// 52: the closure has locals too, and they are not locals of the clause).
const INNER: [Part; 9] = [
    ("closure", "let g = || { P; () }; g()"),
    ("made closure", "let g = wrap(|| { P; () }); g()"),
    ("callback", "app(|| { P; () })"),
    ("callback in a closure", "let g = || { app(|| { P; () }) }; g()"),
    ("loop", "let g = || { for i in 0..2 { P } }; g()"),
    ("scope", "let g = || { scope { s => { P } } }; g()"),
    (
        "clause in a closure",
        "let g = || { handle F { fn f(k) { P; resume(()) } } in f(1) }; g()",
    ),
    (
        "closure in that clause",
        "let g = || { handle F { fn f(k) { let q = || { P; () }; q(); resume(()) } } in f(1) }; g()",
    ),
    (
        "closure of a closure",
        "let g = { let h = || || { P; () }; h() }; g()",
    ),
];

/// A local of the closure, and the function value that captures it.
const CAPTURED: [Part; 7] = [
    ("reference", "{ let a = &w[0]; P(|| print(a)) }"),
    ("list reference", "{ let a = &w; P(|| print(a[0])) }"),
    ("closure", "{ let a = || print(w[0]); P(|| a()) }"),
    (
        "closure with a reference",
        "{ let b = &w[0]; let a = || print(b); P(|| a()) }",
    ),
    ("made closure", "{ let a = &w[0]; P(wrap(|| print(a))) }"),
    ("change", "{ let a = &w; P(|| { a[0] = 7; () }) }"),
    (
        "other reference",
        "{ let a = &z[0]; a = &w[0]; P(|| print(a)) }",
    ),
];

/// The code after the handler: `R` runs the stored function value.
const AFTER: [Part; 4] = [
    ("clean", "R"),
    ("cleared list", "w.clear(); R"),
    (
        "task that writes",
        "scope { s => { s.spawn(|| { w[0] = 4; () }); R } }",
    ),
    (
        "task that runs it",
        "scope { s => { s.spawn(|| { R; () }); w[0] = 4 } }",
    ),
];

/// The program with number `seed` of the fourth test.
fn inner(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (at, code) = INNER[take(&mut n, INNER.len())];
    let (value, text) = CAPTURED[take(&mut n, CAPTURED.len())];
    let (place, decl, put, run) = FUNCTIONS[take(&mut n, 3)];
    let (after, form) = AFTER[take(&mut n, AFTER.len())];
    let from = text.find("P(").unwrap();
    let to = text.rfind(") }").unwrap();
    let put = put.replacen('@', &text[from + 2..to], 1);
    let text = format!("{}{put}{}", &text[..from], &text[to + 1..]);
    let code = code.replacen('P', &text, 1);
    let form = form.replacen('R', run, 1);
    let start = "let w: Vec<u64> = [1]; let z: Vec<u64> = [2];";
    (
        format!("{HEAD}fn main() {{ {start} {decl} handle E {{ fn e(k) {{ {code}; resume(()) }} }} in e(1); {form} }}\n"),
        format!("{at}, {value}, {place}, {after}"),
    )
}

/// The programs of `results` with the part [`CLEAN`] that the checker refuses.
fn refused(results: &[(differential::seeded::Case, differential::seeded::Outcome)]) -> Vec<&str> {
    results
        .iter()
        .filter(|(c, o)| c.kind.rsplit(", ").any(|x| x == CLEAN) && o.rejected)
        .map(|(c, _)| c.kind.as_str())
        .collect()
}

#[test]
fn the_handled_code_does_not_use_a_local_that_ended() {
    let all = PLACES.len() * CLAUSES.len() * USES.len();
    let results = outcomes("CLAUSE_LEFTOVERS", u64::try_from(all).unwrap(), leftover);
    assert_sound("CLAUSE_LEFTOVERS", &results);
    let mut bad = refused(&results);
    bad.retain(|k| !k.contains("after the handler"));
    assert!(bad.is_empty(), "false errors: {} {bad:#?}", bad.len());
    let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
    assert!(faults * 2 > results.len(), "{faults} of {}", results.len());
}

#[test]
fn a_later_run_does_not_change_a_local_in_use() {
    let all = FUNCTIONS.len() * VALUES.len() * HOLDS.len() * LATER.len();
    let results = outcomes("CLAUSE_LATER_RUNS", u64::try_from(all).unwrap(), later_run);
    assert_sound("CLAUSE_LATER_RUNS", &results);
    let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
    assert!(faults * 3 > results.len(), "{faults} of {}", results.len());
}

#[test]
fn a_task_does_not_race_with_a_later_run() {
    let all = VARIABLES.len() * 3 * TASKS.len();
    let results = outcomes("CLAUSE_TASKS", u64::try_from(all).unwrap(), task);
    assert_sound("CLAUSE_TASKS", &results);
    // A clause that starts the task can run again, so for the checker the
    // task can run two times at the same time.
    let mut bad = refused(&results);
    bad.retain(|k| !k.contains("task of a later run") && !k.contains("its later run"));
    assert!(bad.is_empty(), "false errors: {} {bad:#?}", bad.len());
    let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
    assert!(faults * 3 > results.len(), "{faults} of {}", results.len());
}

#[test]
fn a_stored_closure_keeps_the_locals_of_its_maker() {
    let all = INNER.len() * CAPTURED.len() * 3 * AFTER.len();
    let results = outcomes("CLAUSE_INNER", u64::try_from(all).unwrap(), inner);
    assert_sound("CLAUSE_INNER", &results);
    let mut bad = refused(&results);
    // An old false W0601: the checker does not know that a function value of
    // `wrap` in a field is not linear there.
    bad.retain(|k| *k != "closure of a closure, made closure, field, clean");
    assert!(bad.is_empty(), "false errors: {} {bad:#?}", bad.len());
    let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
    assert!(faults * 2 > results.len(), "{faults} of {}", results.len());
}

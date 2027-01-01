//! Closures that another closure wraps or makes, given to a callee or to a
//! handler (hole hunt round 71).
//!
//! - `held(|| z(), ..)`: the callee keeps the result across other code of the
//!   caller. The check had what the callback gives back itself, and not what
//!   `z` gives back.
//! - `run_note(|| zk())`: `zk` starts a task, and then `run_note` performs an
//!   operation. The clause changes what the task reads.
//! - `run(zz())` with `let zz = || || print(n)`: the clause starts the closure
//!   as a task while the code after `run` changes `n`. The facts of the task had
//!   no read of `n`.
//!
//! The test makes each combination of the tables.
//! `CLOSURES_THROUGH_CALLS_FROM` and `CLOSURES_THROUGH_CALLS_COUNT` select some
//! of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes};

/// The items of each program.
const HEAD: &str = "struct L<T> { l: T }
effect Note { fn note() }
effect Run { fn run(g: fn()) }
fn id<T>(t: T) -> T { t }
fn one(g: fn()) { g() }
fn run_note(g: fn()) / Note { g(); note() }
fn run_note2(g: fn()) / Note { let h = || g(); h(); note() }
fn held<T>(k: fn() -> T, c: fn(), u: fn(T)) { let r = k(); c(); u(r) }
fn held2<T>(k: fn() -> T, c: fn(), u: fn(T)) { held(k, c, u) }
fn twice<T>(k: fn() -> T, c: fn(), u: fn(T)) { c(); let r = k(); let q = k(); u(r) }
";

/// The closures that stand for the closure `z`: the code before, and the value.
const WRAPS: [(&str, &str); 9] = [
    ("", "z"),
    ("", "|| z()"),
    ("let y = || z();", "|| y()"),
    ("", "|| { let y = || z(); y() }"),
    ("let m = || || z();", "m()"),
    ("", "id(z)"),
    ("let h = L { l: z };", "|| { let g = h.l; g() }"),
    ("let h = [z];", "|| { let g = h[0]; g() }"),
    ("let m = || L { l: || z() }; let h = m();", "h.l"),
];

/// A callee that keeps the result of `z`: the closure `z`, the other code of the
/// caller, and the callee. `$` is the list that changes.
const HELD: [(&str, &str, &str); 5] = [
    ("|| &v[0]", "|| $.push(1)", "held"),
    ("|| &v[0]", "|| $.clear()", "held2"),
    ("|| v.get(0)", "|| $.push(1)", "held"),
    ("|| { $.push(5); &v[0] }", "|| ()", "twice"),
    ("|| { let e = &v[0]; $.push(5); e }", "|| ()", "held"),
];

/// A task of `z`, and the change of the clause: `$` is the variable.
const TASKS: [(&str, &str); 4] = [
    ("print(n)", "$n = 3"),
    ("print(n)", "$n += 3"),
    ("print(v.len())", "$v.push(3)"),
    ("print(v[0])", "$v.push(3)"),
];

/// The callees that run a function and then perform an operation.
const NOTES: [&str; 3] = [
    "run_note(ARG)",
    "run_note2(ARG)",
    "{ let w0 = ARG; one(|| run_note(w0)) }",
];

/// How a body makes the closure `CODE` that it gives to the operation.
const MADE: [&str; 9] = [
    "run(CODE)",
    "let zz = || CODE; run(zz())",
    "let zz = || CODE; let g = zz(); run(g)",
    "let zz = || L { l: CODE }; let h = zz(); run(h.l)",
    "let zz = || [CODE]; let h = zz(); run(h[0])",
    "let zz = || (CODE, 1); let p = zz(); run(p.0)",
    "let zz = || || CODE; let y = zz(); run(y())",
    "let g: fn() = || (); let zz = || CODE; g = zz(); run(g)",
    "run(id(CODE))",
];

/// The code of the closure, and the change after the operation.
const AFTER: [(&str, &str); 3] = [
    ("|| print(n)", "n += 1"),
    ("|| print(v.len())", "v.push(1)"),
    ("|| print(t.l)", "t.l = 4"),
];

/// Takes the next part of a program number.
const fn take(n: &mut usize, len: usize) -> usize {
    let part = *n % len;
    *n /= len;
    part
}

/// The number of programs of each kind.
const COUNTS: [usize; 3] = [
    HELD.len() * WRAPS.len() * 2,
    TASKS.len() * WRAPS.len() * NOTES.len() * 2,
    AFTER.len() * MADE.len() * 2,
];

/// A callee keeps a result across a change.
fn held(n: &mut usize, clean: bool) -> String {
    let (z, other, callee) = HELD[take(n, HELD.len())];
    let (before, value) = WRAPS[take(n, WRAPS.len())];
    let list = if clean { "ov" } else { "v" };
    let (z, other) = (z.replace('$', list), other.replace('$', list));
    format!("let z = {z}; {before} {callee}({value}, {other}, |r| print(r))")
}

/// A clause changes what a task reads.
fn task(n: &mut usize, clean: bool) -> String {
    let (task, change) = TASKS[take(n, TASKS.len())];
    let (before, value) = WRAPS[take(n, WRAPS.len())];
    let note = NOTES[take(n, NOTES.len())].replace("ARG", value);
    let change = change.replace('$', if clean { "o" } else { "" });
    format!(
        "scope {{ s => {{ let z = || {{ s.spawn(|| {task}); () }}; {before} \
         handle Note {{ fn note() {{ {change}; resume(()) }} }} in {{ {note} }} }} }}"
    )
}

/// A clause starts a closure as a task. In a clean program the task ends before
/// the `resume`.
fn clause(n: &mut usize, clean: bool) -> String {
    let (code, change) = AFTER[take(n, AFTER.len())];
    let made = MADE[take(n, MADE.len())].replace("CODE", code);
    let run = if clean {
        "scope { s => { s.spawn(g); } }; resume(())"
    } else {
        "scope { s => { s.spawn(g); resume(()) } }"
    };
    format!(
        "handle Run {{ fn run(g) {{ {run} }} }} in \
         {{ let n = 1; let v: Vec<u64> = [1]; let t = L {{ l: 1 }}; {made}; {change} }}"
    )
}

/// The program with number `seed`.
fn program(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let mut kind = 0;
    while n >= COUNTS[kind] {
        n -= COUNTS[kind];
        kind += 1;
    }
    let clean = take(&mut n, 2) == 1;
    let body = match kind {
        0 => held(&mut n, clean),
        1 => task(&mut n, clean),
        _ => clause(&mut n, clean),
    };
    (
        format!(
            "{HEAD}fn main() / async {{ let v: Vec<u64> = [1]; let ov: Vec<u64> = [2]; \
             let n = 1; let on = 1; {body} }}\n"
        ),
        format!("{}: {body}", if clean { "clean" } else { "bad" }),
    )
}

#[test]
fn a_closure_keeps_its_effects_through_a_call() {
    let all: usize = COUNTS.iter().sum();
    let results = outcomes(
        "CLOSURES_THROUGH_CALLS",
        u64::try_from(all).unwrap(),
        program,
    );
    assert_sound("CLOSURES_THROUGH_CALLS", &results);
    for (c, o) in &results {
        let clean = c.kind.starts_with("clean");
        assert_eq!(o.fault.is_some(), !clean, "the oracle: {}", c.kind);
        assert_eq!(o.rejected, !clean, "the checker: {}", c.kind);
    }
}

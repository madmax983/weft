//! Code that stops in the middle leaves its changes behind (hole hunt round
//! 43).
//!
//! `let x = [2]; m.0 = &x; stop(); m.0 = &v`: `stop` performs an operation
//! whose clause does not resume. The code after it does not run, so `m` has a
//! reference to a local that ended. The code can be in a clause, in a closure
//! or in a task.
//!
//! A task that fails stops the other code of its scope too, at a `sleep` or at
//! a `join`. A `handle Fail` around the scope goes on after it. Its clause runs
//! after the locals of the scope ended (round 46), also if the scope is in a
//! callee (round 47), and if a branch of a `fork` fails (round 48).
//!
//! The code can be in a clause, and its handler in a clause of another handler
//! (round 53). The code after its handler can give the variable a new value
//! (round 54). A clause can wait at its `resume` while the handled code stops
//! (round 57).
//!
//! The tests make each combination of their parts. `STOPPED_CODE_FROM` and
//! `STOPPED_CODE_COUNT` (and `STOPPED_TASKS_...`) select some of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes};

/// A part of a program: a name, and its text.
type Part = (&'static str, &'static str);

/// The effects and the callees of each program.
const HEAD: &str = "effect Stop { fn stop(k: u64) }
effect E { fn e(k: u64) }
effect G { fn g(k: u64) }
fn put(m: &(&u64, u64), x: &u64) { m.0 = x }
fn clr(v: &Vec<u64>) { v.clear() }
fn wrap(f: fn()) -> fn() { || f() }
fn wait() { sleep(20.ms) }
fn app(f: fn()) { f() }
fn beside(f: fn()) { scope { s => { s.spawn(|| { fail(\"x\"); () }); f() } } }
fn limit(f: fn()) { with_timeout(5.ms, || f()) }
";

/// A variable that holds a reference: its declaration, a new value `@` and
/// the use after the code stopped.
const HOLDERS: [(&str, &str, &str, &str); 8] = [
    ("variable", "let m: &u64 = &v[0];", "m = @", "print(m)"),
    (
        "tuple",
        "let m: (&u64, u64) = (&v[0], 1);",
        "m.0 = @",
        "print(m.0)",
    ),
    (
        "nested tuple",
        "let m: ((&u64, u64), u64) = ((&v[0], 1), 1);",
        "m.0.0 = @",
        "print(m.0.0)",
    ),
    (
        "element",
        "let m: Vec<&u64> = [&v[0]];",
        "m[0] = @",
        "print(m[0])",
    ),
    (
        "list",
        "let m: Vec<&u64> = [&v[0]];",
        "{ m.clear(); m.push(@) }",
        "print(m[0])",
    ),
    (
        "callee",
        "let m: (&u64, u64) = (&v[0], 1);",
        "put(&m, @)",
        "print(m.0)",
    ),
    (
        "closure",
        "let m: &u64 = &v[0]; let z = |q: &u64| { m = q };",
        "z(@)",
        "print(m)",
    ),
    (
        "function",
        "let m: fn() = { let q = &v[0]; || print(q) };",
        "{ let q = @; m = || print(q) }",
        "m()",
    ),
];

/// The code that stops at `#`: `P(..)` is a new value of the holder.
const CODE: [Part; 9] = [
    ("local", "let x: Vec<u64> = [2]; P(&x[0]); #; P(&v[0])"),
    (
        "reference to a local",
        "let x: Vec<u64> = [2]; let y = &x; P(&y[0]); #; P(&v[0])",
    ),
    (
        "moved local",
        "let x: Vec<u64> = [2]; P(&x[0]); let y = x; #; P(&v[0]); print(y.len())",
    ),
    ("change", "v.clear(); #; P(&w[0])"),
    (
        "change in a closure",
        "let c = || v.clear(); c(); #; P(&w[0])",
    ),
    ("change in a callee", "clr(&v); if n > 0 { # }; P(&w[0])"),
    (
        "change of the new value",
        "P(&w[0]); w.clear(); #; P(&v[0])",
    ),
    ("new value", "v = [7]; #; P(&w[0])"),
    ("clean", "#; v.clear(); P(&w[0])"),
];

/// How the code stops: the text for `#`, and the handler around the code.
const STOPS: [(&str, &str, &str); 4] = [
    (
        "operation",
        "stop(1)",
        "handle Stop { fn stop(k) { () } } in { B }",
    ),
    (
        "failure",
        "fail(\"x\")",
        "handle Fail { fn fail(k) { () } } in { B }",
    ),
    (
        "clause of another handler",
        "g(1)",
        "handle Stop { fn stop(k) { () } } in { handle G { fn g(k) { stop(k) } } in { B } }",
    ),
    (
        "time limit",
        "wait()",
        "handle Fail { fn fail(k) { () } } in { with_timeout(5.ms) { B } }",
    ),
];

/// Where the code `C` is.
const PLACES: [Part; 7] = [
    ("handled body", "C"),
    ("closure", "{ let g = || { C }; g() }"),
    ("made closure", "{ let g = wrap(|| { C }); g() }"),
    ("clause", "handle E { fn e(k) { C; resume(()) } } in e(1)"),
    (
        "clause after its resume",
        "handle E { fn e(k) { resume(()); C } } in e(1)",
    ),
    (
        "closure of a clause",
        "handle E { fn e(k) { let g = || { C }; g(); resume(()) } } in e(1)",
    ),
    ("scope", "scope { s => C }"),
];

/// Takes the next part of a program number.
const fn take(n: &mut usize, len: usize) -> usize {
    let part = *n % len;
    *n /= len;
    part
}

/// The code `code` with the text `stop` for `#` and the store `put` for `P`.
fn code_of(code: &str, stop: &str, put: &str) -> String {
    let mut out = String::new();
    let code = code.replace('#', stop);
    let mut rest = code.as_str();
    while let Some((before, after)) = rest.split_once("P(") {
        let (value, tail) = after.split_once(')').unwrap();
        out.push_str(before);
        out.push_str(&put.replace('@', value));
        rest = tail;
    }
    out + rest
}

/// The text of the program with the variable `decl`, the code `body` and the
/// use `read`.
fn program(decl: &str, body: &str, read: &str) -> String {
    let start = "let n = 1; let v: Vec<u64> = [1]; let w: Vec<u64> = [3];";
    format!("{HEAD}fn main() {{ {start} {decl} {body}; {read} }}\n")
}

/// The program with number `seed` of the first test.
fn stopped(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (holder, decl, put, read) = HOLDERS[take(&mut n, HOLDERS.len())];
    let (what, code) = CODE[take(&mut n, CODE.len())];
    let (how, stop, handler) = STOPS[take(&mut n, STOPS.len())];
    let (at, form) = PLACES[take(&mut n, PLACES.len())];
    let code = code_of(code, stop, put);
    let body = handler.replacen('B', &form.replacen('C', &code, 1), 1);
    (
        program(decl, &body, read),
        format!("{holder}, {how}, {at}, {what}"),
    )
}

/// The code `C` stops before `A`, which gives the holder a new value.
const BEFORE: [Part; 2] = [
    ("new value after it", "C; A; ()"),
    (
        "new value after a closure",
        "let a = || { C; () }; a(); A; ()",
    ),
];

/// The program with number `seed` of the sixth test: the code after the place
/// gives the holder a new value, but it does not run.
fn stopped_before_a_new_value(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (holder, decl, put, read) = HOLDERS[take(&mut n, HOLDERS.len())];
    let (what, code) = CODE[take(&mut n, CODE.len())];
    let (how, stop, handler) = STOPS[take(&mut n, STOPS.len())];
    let (at, form) = PLACES[take(&mut n, PLACES.len())];
    let (before, all) = BEFORE[take(&mut n, BEFORE.len())];
    let code = form.replacen('C', &code_of(code, stop, put), 1);
    let new = code_of("P(&fresh[0])", stop, put);
    let body = all.replacen('A', &new, 1).replacen('C', &code, 1);
    let decl = format!("{decl} let fresh: Vec<u64> = [9];");
    (
        program(&decl, &handler.replacen('B', &body, 1), read),
        format!("{holder}, {how}, {at}, {before}, {what}"),
    )
}

/// The handled code that stops at `S` while a clause of `E` waits at its
/// `resume`. The code `A` after it gives the holder a new value.
const WAITING: [Part; 5] = [
    ("handled code", "{ e(1); S; A; () }"),
    ("two operations", "{ e(1); e(2); S; A; () }"),
    ("closure", "{ let a = || { e(1); S; () }; a(); A; () }"),
    (
        "operation in a clause",
        "handle G { fn g(k) { e(k); S; resume(()) } } in { g(1); A; () }",
    ),
    ("scope", "{ e(1); scope { s => { S; () } }; A; () }"),
];

/// The program with number `seed` of the seventh test: the code of the holder
/// is in a clause that waits at `#`.
fn stopped_while_a_clause_waits(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (holder, decl, put, read) = HOLDERS[take(&mut n, HOLDERS.len())];
    let (what, code) = CODE[take(&mut n, CODE.len())];
    let (how, stop, handler) = STOPS[take(&mut n, STOPS.len())];
    let (at, form) = WAITING[take(&mut n, WAITING.len())];
    // The new value after the `handle` hides no invalid reference.
    let (last, after) = [("no more code", ""), ("new value", "; A")][take(&mut n, 2)];
    let new = code_of("P(&fresh[0])", stop, put);
    let form = form.replacen('S', stop, 1).replacen('A', &new, 1);
    let after = after.replacen('A', &new, 1);
    let code = code_of(code, "resume(())", put);
    let body = format!("handle E {{ fn e(k) {{ {code} }} }} in {form}{after}; ()");
    let decl = format!("{decl} let fresh: Vec<u64> = [9];");
    (
        program(&decl, &handler.replacen('B', &body, 1), read),
        format!("{holder}, {how}, {at}, {last}, {what}"),
    )
}

/// A scope where a task fails (`F`) while other code of the scope (`C`)
/// waits: the text for `#`, and the scope.
const SCOPES: [(&str, &str, &str); 12] = [
    ("scope body", "sleep(20.ms)", "s.spawn(|| { F; () }); C"),
    (
        "scope body in a callee",
        "wait()",
        "s.spawn(|| { F; () }); C",
    ),
    (
        "scope body at a join",
        "{ let t = s.spawn(|| { sleep(3.ms); 1 }); print(t.join()) }",
        "s.spawn(|| { F; () }); C",
    ),
    (
        "closure of the scope body",
        "wait()",
        "s.spawn(|| { F; () }); let g = || { C }; g()",
    ),
    (
        "clause",
        "sleep(20.ms)",
        "s.spawn(|| { F; () }); handle E { fn e(k) { C; resume(()) } } in e(1)",
    ),
    (
        "handled body",
        "sleep(20.ms)",
        "s.spawn(|| { F; () }); handle E { fn e(k) { resume(()) } } in { e(1); C }",
    ),
    (
        "inner handler of the failure",
        "sleep(20.ms)",
        "s.spawn(|| { F; () }); handle Fail { fn fail(k) { () } } in { C }",
    ),
    (
        "inner scope",
        "sleep(20.ms)",
        "s.spawn(|| { F; () }); scope { q => { C } }",
    ),
    (
        "inner scope at a join",
        "{ let t = q.spawn(|| { sleep(3.ms); 1 }); print(t.join()) }",
        "s.spawn(|| { F; () }); scope { q => { C } }",
    ),
    (
        "another task",
        "sleep(20.ms)",
        "s.spawn(|| { C; () }); s.spawn(|| { F; () }); ()",
    ),
    (
        "the task that fails",
        "fail(\"x\")",
        "s.spawn(|| { C; () }); sleep(1.ms)",
    ),
    (
        "a task while the scope body fails",
        "sleep(20.ms)",
        "s.spawn(|| { C; () }); sleep(1.ms); F",
    ),
];

/// The program with number `seed` of the second test.
fn stopped_by_a_task(seed: u64) -> (String, String) {
    a_task_fails(seed, false)
}

/// The program with number `seed` of the third test.
fn read_by_the_clause(seed: u64) -> (String, String) {
    a_task_fails(seed, true)
}

/// A program where a task fails. The use of the holder is in the clause of
/// `Fail` (`in_clause`), or it is after the handler.
fn a_task_fails(seed: u64, in_clause: bool) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (holder, decl, put, read) = HOLDERS[take(&mut n, HOLDERS.len())];
    let (what, code) = CODE[take(&mut n, CODE.len())];
    let (at, wait, form) = SCOPES[take(&mut n, SCOPES.len())];
    let code = code_of(code, wait, put);
    let body = form.replacen('F', "fail(\"x\")", 1).replacen('C', &code, 1);
    let (clause, read) = if in_clause {
        (read, "()")
    } else {
        ("()", read)
    };
    let body = format!(
        "handle Fail {{ fn fail(k) {{ {clause} }} }} in {{ scope {{ s => {{ {body} }} }} }}"
    );
    (
        program(decl, &body, read),
        format!("{holder}, {at}, {what}"),
    )
}

/// Where the scope of the task that fails is: the code `C` can be in a closure
/// or in a value that a callee runs in its own scope.
const CALLS: [Part; 11] = [
    ("closure", "{ let g = || { SCOPE }; g() }"),
    ("made closure", "{ let g = wrap(|| { SCOPE }); g() }"),
    ("argument", "app(|| { SCOPE })"),
    ("scope of a callee", "beside(|| { C })"),
    (
        "made closure in the scope of a callee",
        "{ let g = wrap(|| { C }); beside(g) }",
    ),
    (
        "clause in the scope of a callee",
        "beside(|| handle E { fn e(k) { C; resume(()) } } in e(1))",
    ),
    ("time limit of a callee", "limit(|| { C })"),
    (
        "clause around the scope",
        "handle E { fn e(k) { SCOPE; resume(()) } } in e(1)",
    ),
    ("loop", "for i in [1, 2] { SCOPE }"),
    (
        "fork",
        "{ fork(|| { C; () }, || { sleep(1.ms); fail(\"x\"); () }); () }",
    ),
    (
        "fork of a clause",
        "handle E { fn e(k) { fork(|| { C; () }, || { sleep(1.ms); fail(\"x\"); () }); resume(()) } } in e(1)",
    ),
];

/// The program with number `seed` of the fourth test: the scope is in a
/// callee, and the clause of `Fail` or the code after it uses the holder.
fn stopped_in_a_call(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (holder, decl, put, read) = HOLDERS[take(&mut n, HOLDERS.len())];
    let (what, code) = CODE[take(&mut n, CODE.len())];
    let (at, form) = CALLS[take(&mut n, CALLS.len())];
    let in_clause = take(&mut n, 2) == 0;
    let code = code_of(code, "wait()", put);
    let form = form.replacen(
        "SCOPE",
        "scope { s => { s.spawn(|| { fail(\"x\"); () }); C } }",
        1,
    );
    let (clause, read) = if in_clause {
        (read, "()")
    } else {
        ("()", read)
    };
    let body = format!(
        "handle Fail {{ fn fail(k) {{ {clause} }} }} in {{ {} }}",
        form.replacen('C', &code, 1)
    );
    (
        program(decl, &body, read),
        format!("{holder}, {at}, {in_clause}, {what}"),
    )
}

/// The code of a clause that stops an inner handler `C` (hole hunt round 53).
const WAYS: [(&str, &str, &str); 4] = [
    (
        "failed task",
        "wait()",
        "scope { s => { s.spawn(|| { fail(\"x\"); () }); C } }",
    ),
    ("time limit", "wait()", "with_timeout(5.ms, || { C })"),
    ("failure", "fail(\"x\")", "C"),
    (
        "operation",
        "stop(1)",
        "handle Stop { fn stop(k) { () } } in { C }",
    ),
];

/// The inner handler: `B` is the code that stops.
const INNER: [Part; 4] = [
    (
        "clause",
        "handle G { fn g(k) { B; resume(()) } } in { g(1); () }",
    ),
    (
        "clause with no resume",
        "handle G { fn g(k) { B; () } } in { g(1); () }",
    ),
    (
        "closure in the clause",
        "handle G { fn g(k) { let i = || { B; () }; i(); resume(()) } } in { g(1); () }",
    ),
    (
        "handled code",
        "handle G { fn g(k) { resume(()) } } in { g(1); B; () }",
    ),
];

/// The outer handler: `C` is the code of its clause.
const OUTER: [Part; 3] = [
    ("one handler", "handle E { fn e(k) { C; resume(()) } } in { e(1); () }"),
    ("no resume", "handle E { fn e(k) { C; () } } in { e(1); () }"),
    (
        "two handlers",
        "handle E { fn e(k) { handle E { fn e(k) { C; resume(()) } } in { e(k); () }; resume(()) } } in { e(1); () }",
    ),
];

/// The program with number `seed` of the fifth test: a handler in a clause of
/// another handler.
fn stopped_in_two_clauses(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (holder, decl, put, read) = HOLDERS[take(&mut n, HOLDERS.len())];
    let (what, code) = CODE[take(&mut n, CODE.len())];
    let (way, stop, around) = WAYS[take(&mut n, WAYS.len())];
    let (inner, inside) = INNER[take(&mut n, INNER.len())];
    let (outer, outside) = OUTER[take(&mut n, OUTER.len())];
    let code = code_of(code, stop, put);
    let body = outside
        .replacen('C', &around.replacen('C', inside, 1), 1)
        .replacen('B', &code, 1);
    let body = format!("handle Fail {{ fn fail(k) {{ () }} }} in {{ {body}; () }}");
    (
        program(decl, &body, read),
        format!("{holder}, {way}, {inner}, {outer}, {what}"),
    )
}

/// Checks that at least one of `per` programs of `results` has a fault, and
/// that the checker accepts some program with the part `clean`.
fn assert_useful(
    results: &[(differential::seeded::Case, differential::seeded::Outcome)],
    per: usize,
) {
    let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
    assert!(
        faults * per > results.len(),
        "{faults} of {}",
        results.len()
    );
    let mut clean = results.iter().filter(|(c, _)| c.kind.ends_with(", clean"));
    assert!(
        clean.any(|(_, o)| !o.rejected),
        "each clean program is refused"
    );
}

#[test]
fn stopped_code_leaves_no_invalid_reference() {
    let all = HOLDERS.len() * CODE.len() * STOPS.len() * PLACES.len();
    let results = outcomes("STOPPED_CODE", u64::try_from(all).unwrap(), stopped);
    assert_sound("STOPPED_CODE", &results);
    assert_useful(&results, 2);
}

#[test]
fn code_that_a_failed_task_stops_leaves_no_invalid_reference() {
    let all = HOLDERS.len() * CODE.len() * SCOPES.len();
    let results = outcomes(
        "STOPPED_TASKS",
        u64::try_from(all).unwrap(),
        stopped_by_a_task,
    );
    assert_sound("STOPPED_TASKS", &results);
    assert_useful(&results, 2);
}

#[test]
fn the_clause_of_a_failed_task_reads_no_invalid_reference() {
    let all = HOLDERS.len() * CODE.len() * SCOPES.len();
    let results = outcomes(
        "STOPPED_CLAUSES",
        u64::try_from(all).unwrap(),
        read_by_the_clause,
    );
    assert_sound("STOPPED_CLAUSES", &results);
    assert_useful(&results, 8);
}

#[test]
fn a_failure_in_a_callee_leaves_no_invalid_reference() {
    let all = 2 * HOLDERS.len() * CODE.len() * CALLS.len();
    let results = outcomes(
        "STOPPED_CALLS",
        u64::try_from(all).unwrap(),
        stopped_in_a_call,
    );
    assert_sound("STOPPED_CALLS", &results);
    assert_useful(&results, 4);
}

#[test]
fn a_stopped_handler_in_a_clause_leaves_no_invalid_reference() {
    let all = HOLDERS.len() * CODE.len() * WAYS.len() * INNER.len() * OUTER.len();
    let results = outcomes(
        "STOPPED_NESTED",
        u64::try_from(all).unwrap(),
        stopped_in_two_clauses,
    );
    assert_sound("STOPPED_NESTED", &results);
    assert_useful(&results, 2);
}

#[test]
fn a_new_value_after_the_stop_hides_no_invalid_reference() {
    let all = HOLDERS.len() * CODE.len() * STOPS.len() * PLACES.len() * BEFORE.len();
    let results = outcomes(
        "STOPPED_BEFORE",
        u64::try_from(all).unwrap(),
        stopped_before_a_new_value,
    );
    assert_sound("STOPPED_BEFORE", &results);
    assert_useful(&results, 2);
}

#[test]
fn a_clause_that_waits_leaves_no_invalid_reference() {
    let all = HOLDERS.len() * CODE.len() * STOPS.len() * WAITING.len() * 2;
    let results = outcomes(
        "STOPPED_WAITING",
        u64::try_from(all).unwrap(),
        stopped_while_a_clause_waits,
    );
    assert_sound("STOPPED_WAITING", &results);
    assert_useful(&results, 3);
}

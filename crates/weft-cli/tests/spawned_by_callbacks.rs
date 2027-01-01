//! A callback of a caller starts a task on a scope of its maker, and the task
//! has a place of the callee (hole hunt round 83).
//!
//! `fn outer(g: fn(fn())) { let n = 1; g(|| print(n)); n += 1 }`, which a
//! caller runs with `|x| { s.spawn(x); () }`. The task lives after the call of
//! `g`, so the change of `n` is a race, and the frame of `outer` can end
//! first. The callee does not know that `g` starts a task, and the caller
//! does not see the place.
//!
//! The tests make each combination of the tables. `SPAWNED_LOCALS_FROM` and
//! `SPAWNED_LOCALS_COUNT` (also `SPAWNED_VALUES_..`) select some of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes};

/// The items of each program.
const HEAD: &str = "struct C { n: u64 }
struct F { f: fn() }
fn ap(g: fn(fn()), x: fn()) / async { g(x) }
fn mk(f: fn(fn())) -> fn(fn()) { |x| f(x) }
";

/// The callback of the caller: what comes before, and the value.
const CALLBACKS: [(&str, &str); 8] = [
    ("", "|x| { s.spawn(x); () }"),
    ("let cb = |x: fn()| { s.spawn(x); () };", "cb"),
    ("let cb = |x: fn()| { let t = s.spawn(x); () };", "cb"),
    ("let cb = mk(|x| { s.spawn(x); () });", "cb"),
    ("", "|x| { s.spawn(|| x()); () }"),
    ("", "|x| { let t = s.spawn(x); t.join() }"),
    ("", "|x| x()"),
    ("", "|x| { let z = || { s.spawn(x); () }; z() }"),
];

/// The callee, and its call: `P` is the place of the task.
const CALLEES: [(&str, &str, &str); 4] = [
    ("fn outer(g: fn(fn())) / async { let n = 1; GIVE; AFTER }", "outer(CB)", "n"),
    ("fn outer(g: fn(fn()), c: &C) / async, mut(c) { GIVE; AFTER }", "outer(CB, &c)", "c.n"),
    ("", "{ let o = |g: fn(fn())| { let n = 1; GIVE; AFTER }; o(CB) }", "n"),
    ("fn in1(g: fn(fn())) / async { let n = 1; GIVE; AFTER }\nfn outer(g: fn(fn())) / async { in1(g) }", "outer(CB)", "n"),
];

/// How the callee gives the function value.
const GIVES: [&str; 6] = [
    "g(|| USE)",
    "ap(g, || USE)",
    "let m = || || USE; g(m())",
    "let h = || USE; g(h)",
    "g(|| { let z = || USE; z() })",
    "let h = || g(|| USE); h()",
];

/// What the callee does then.
const AFTER: [&str; 5] = [
    "()",
    "P += 1",
    "print(P)",
    "scope { s2 => s2.spawn(|| { P += 1 }) }",
    "let m = || { P += 1 }; m()",
];

/// What the value does.
const USES: [&str; 2] = ["print(P)", "{ P += 1 }"];

/// How a callee gives a value `f` of its own caller, or a place, to the callback.
const VALUES: [&str; 14] = [
    "g(f)",
    "g(|| f())",
    "let z = || g(f); z()",
    "let z = || g(|| f()); z()",
    "let m = f; g(m)",
    "ap(g, f)",
    "ap(g, || f())",
    "g(|| { f(); print(c.n) })",
    "let z = || { let k = || f(); g(k) }; z()",
    "g(|| print(P.n))",
    "ap(g, || print(P.n))",
    "let h2 = || g(|| print(P.n)); h2()",
    "g(|| { P.n += 1 })",
    "g(|| { f(); print(P.n) })",
];

/// The value `f`.
const GIVEN: [&str; 3] = ["|| print(c.n)", "|| ()", "|| print(d.n)"];

/// What the callee does then.
const THEN: [&str; 7] = [
    "()",
    "f()",
    "P.n += 1",
    "print(P.n)",
    "h(&P)",
    "scope { s2 => s2.spawn(|| h(&P)) }",
    "let k = || h(&P); k()",
];

/// The value `h`.
const OTHER: [&str; 2] = ["|y| ()", "|y| { y.n += 1 }"];

/// The callbacks that start a task.
const SPAWNS: [&str; 2] = [
    "|x| { s.spawn(x); () }",
    "|x| { let z = || { s.spawn(x); () }; z() }",
];

/// What the caller does while the task runs.
const MAKER: [&str; 2] = ["()", "c.n += 1"];

/// Takes the next part of a program number.
const fn take(n: &mut usize, len: usize) -> usize {
    let part = *n % len;
    *n /= len;
    part
}

/// The program with number `seed`: the value has a place of the callee.
fn local(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let (before, callback) = CALLBACKS[take(&mut n, CALLBACKS.len())];
    let (top, call, place) = CALLEES[take(&mut n, CALLEES.len())];
    let give = GIVES[take(&mut n, GIVES.len())];
    let after = AFTER[take(&mut n, AFTER.len())];
    let code = USES[n];
    let fill = |s: &str| {
        s.replace("GIVE", give)
            .replace("AFTER", after)
            .replace("USE", code)
            .replace('P', place)
    };
    (
        format!(
            "{HEAD}{}\nfn main() / async {{\n let c = C {{ n: 0 }}\n scope {{ s =>\n {before} {}\n () \
             }}\n print(c.n)\n}}\n",
            fill(top),
            fill(call).replace("CB", callback)
        ),
        format!("{callback} | {} | {call}", fill("GIVE; AFTER")),
    )
}

/// The program with number `seed`: the callee gives a value of its own caller.
fn value(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let give = VALUES[take(&mut n, VALUES.len())];
    let given = GIVEN[take(&mut n, GIVEN.len())];
    let then = THEN[take(&mut n, THEN.len())];
    let other = OTHER[take(&mut n, OTHER.len())];
    let spawn = SPAWNS[take(&mut n, SPAWNS.len())];
    let maker = MAKER[take(&mut n, MAKER.len())];
    let place = ["c", "l"][n];
    let body = format!("{give}; {then}").replace('P', place);
    (
        format!(
            "{HEAD}fn outer(g: fn(fn()), f: fn(), h: fn(&C), c: &C) / async, mut(c) {{ let l = C {{ n: 0 \
             }}; {body} }}\nfn main() / async {{\n let c = C {{ n: 0 }}; let d = C {{ n: 0 }}\n scope {{ \
             s =>\n outer({spawn}, {given}, {other}, &c)\n {maker} }}\n print(c.n + d.n)\n}}\n"
        ),
        format!("{body} | {spawn} | {given} | {other} | {maker}"),
    )
}

#[test]
fn a_task_of_a_callback_with_a_place_of_the_callee() {
    let all = CALLBACKS.len() * CALLEES.len() * GIVES.len() * AFTER.len() * USES.len();
    let results = outcomes("SPAWNED_LOCALS", u64::try_from(all).unwrap(), local);
    assert_sound("SPAWNED_LOCALS", &results);
    // The tables have many programs with a fault, and many that pass.
    if results.len() == all {
        let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
        let passed = results.iter().filter(|(_, o)| !o.rejected).count();
        assert!(faults >= 900 && passed >= 350, "{faults} {passed}");
    }
}

#[test]
fn a_task_of_a_callback_with_a_value_of_the_caller() {
    let all =
        VALUES.len() * GIVEN.len() * THEN.len() * OTHER.len() * SPAWNS.len() * MAKER.len() * 2;
    let results = outcomes("SPAWNED_VALUES", u64::try_from(all).unwrap(), value);
    assert_sound("SPAWNED_VALUES", &results);
    if results.len() == all {
        let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
        let passed = results.iter().filter(|(_, o)| !o.rejected).count();
        assert!(faults >= 1_500 && passed >= 1_500, "{faults} {passed}");
    }
}

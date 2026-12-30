//! A differential test of the checker for functions that run two callbacks of
//! the caller by turns (hole hunt round 26).
//!
//! Each program has a function `mid` with a random body that runs the
//! callbacks `f` and `h` in tasks, closures, clauses, loops and scopes, and
//! that can change the list `v`. A fixed `main` gives it two callbacks that
//! conflict in one way. If the checker accepts the program, no run of it has a
//! fault.
//!
//! In the second test, up to three functions with random bodies call each other
//! (hole hunt round 27). The order of the runs then comes from the summaries, and
//! from the fixpoint of a recursive component.
//!
//! `CALLBACK_TURNS_FROM` and `CALLBACK_TURNS_COUNT` select other seeds
//! (`differential/seeded.rs`), and `CALLEE_TURNS_..` for the second test.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use std::fmt::Write as _;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types and the callees of each program.
const HEAD: &str = "effect Q { fn q() }
struct S { f: fn() }
fn call(a: fn()) { a() }
fn seq(a: fn(), b: fn()) { a(); b() }
fn keep(a: fn()) -> fn() { a }
fn wrap(a: fn()) -> fn() { || a() }
fn bg(a: fn()) / async { scope { s => s.spawn(a); () } }
";

/// The bodies of `main`.
const MAINS: [&str; 6] = [
    // `f` keeps a reference into the list that `h` changes.
    "let w = [1]; let z = [5]; let a: Option<&u64> = None; mid(|| { match a { Some(y) => print(y), None => print(0) }; a = Some(&w[0]) }, || w.push(2), &z)",
    // `f` reads the list that `h` changes: only a race is a fault.
    "let w = [1]; let z = [5]; mid(|| print(w[0]), || w.push(2), &z)",
    // `mid` changes the list that `f` reads.
    "let w = [1]; let z = [5]; mid(|| print(w[0]), || print(z.len()), &w)",
    // `f` holds a reference from the start.
    "let w = [1]; let z = [5]; let r = &w[0]; mid(|| print(r), || w.push(2), &z)",
    // `f` keeps a reference into the list that `mid` changes.
    "let w = [1]; let a: Option<&u64> = None; mid(|| { match a { Some(y) => print(y), None => print(0) }; a = Some(&w[0]) }, || print(3), &w)",
    // Both callbacks change a list.
    "let w = [1]; let z = [5]; mid(|| z.push(3), || w.push(2), &z)",
];

/// The state of a random body: the random numbers, and the next free name.
struct Body<'a> {
    /// The random numbers.
    rng: &'a mut Rng,
    /// The number of names.
    names: u32,
    /// `mid` changes the list `v`.
    pushes: bool,
    /// The program has the operation `q` with a handler around `mid`.
    performs: bool,
    /// The functions `m0`, `m1` and so on that the body can call.
    callees: usize,
}

impl Body<'_> {
    /// A new name that starts with `p`.
    fn name(&mut self, p: &str) -> String {
        self.names += 1;
        format!("{p}{}", self.names)
    }

    /// A function value from the values `have`.
    fn value(&mut self, depth: u32, have: &[String]) -> String {
        let one = self.rng.pick(have);
        if depth == 0 || self.rng.chance(45) {
            return one;
        }
        match self.rng.below(5) {
            0 | 1 => format!("|| {{ {} }}", self.block(depth - 1, have)),
            2 => format!("keep({})", self.value(depth - 1, have)),
            3 => format!("wrap({})", self.value(depth - 1, have)),
            _ => format!("|| {{ {one}() }}"),
        }
    }

    /// One to four statements and `()`.
    fn block(&mut self, depth: u32, have: &[String]) -> String {
        let mut have = have.to_vec();
        let mut out = String::new();
        for _ in 0..=self.rng.below(4) {
            out.push_str(&self.statement(depth, &mut have));
            out.push_str("; ");
        }
        out + "()"
    }

    /// One statement. It can add a function value to `have`.
    fn statement(&mut self, depth: u32, have: &mut Vec<String>) -> String {
        if self.callees > 0 && self.rng.chance(30) {
            let m = self.rng.below(self.callees);
            let (a, b) = (self.rng.pick(have), self.rng.pick(have));
            let task = self.rng.chance(20);
            let call = format!("m{m}({a}, {b}, v, n - 1)");
            return if task && !self.pushes {
                format!("scope {{ t => t.spawn(|| {call}); () }}")
            } else {
                call
            };
        }
        if depth == 0 || self.rng.chance(50) {
            return match self.rng.below(7) {
                0 if self.pushes => "v.push(4)".to_string(),
                1 if self.performs => "q()".to_string(),
                _ => format!("{}()", self.rng.pick(have)),
            };
        }
        let d = depth - 1;
        match self.rng.below(12) {
            0 => {
                let g = self.name("g");
                let s = format!("let {g} = {}", self.value(depth, have));
                have.push(g);
                s
            }
            1 => format!("call({})", self.value(depth, have)),
            2 => format!("seq({}, {})", self.value(d, have), self.value(d, have)),
            3 => {
                let s = self.name("s");
                let (t, b) = (self.value(depth, have), self.block(d, have));
                format!("scope {{ {s} => {s}.spawn({t}); {b} }}")
            }
            4 => {
                let s = self.name("s");
                let (t, b) = (self.value(depth, have), self.block(d, have));
                format!("scope {{ {s} => {s}.spawn({t}).join(); {b} }}")
            }
            5 => format!("for i in 0..2 {{ {} }}", self.block(d, have)),
            6 if self.performs => {
                let (c, b) = (self.block(d, have), self.block(d, have));
                format!("handle Q {{ fn q() {{ {c}; resume(()) }} }} in {{ {b}; q() }}")
            }
            7 => {
                let (c, b) = (self.block(d, have), self.block(d, have));
                format!("handle Fail {{ fn fail(m) {{ {c} }} }} in {{ {b}; fail(\"x\") }}")
            }
            8 => {
                let (b, g) = (self.name("b"), self.name("g"));
                let s = format!(
                    "let {b} = S {{ f: {} }}; let {g} = {b}.f",
                    self.value(d, have)
                );
                have.push(g);
                s
            }
            9 => {
                let (b, g) = (self.name("b"), self.name("g"));
                let (x, y) = (self.value(d, have), self.value(d, have));
                format!("let {b}: Vec<fn()> = [{x}, {y}]; for i in 0..4 {{ let {g} = {b}[i % 2]; {g}() }}")
            }
            10 => format!("bg({})", self.value(depth, have)),
            _ => {
                let (s, g) = (self.name("s"), self.name("g"));
                let (t, b) = (self.value(d, have), self.block(d, have));
                format!("scope {{ {s} => let {g} = || {{ {s}.spawn({t}); () }}; {g}(); {b} }}")
            }
        }
    }
}

/// The program of `seed` and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let kind = rng.pick(&[0, 0, 0, 1, 2, 3, 4, 4, 5]);
    let main = MAINS[kind];
    let depth = 1 + u32::try_from(rng.below(2)).unwrap();
    let performs = rng.chance(30);
    let mut body = Body {
        rng: &mut rng,
        names: 0,
        pushes: kind == 2 || kind == 4,
        performs,
        callees: 0,
    };
    let code = body.block(depth, &["f".to_string(), "h".to_string()]);
    let params = "(f: fn(), h: fn(), v: &Vec<u64>) / async, fail, mut(v)";
    // A handler that the program does not need can hide a hole: the callbacks
    // could perform through it from a task (W0314, W0405).
    let mid = if performs {
        format!(
            "fn run{params}, Q {{ {code} }}
fn mid{params} {{ handle Q {{ fn q() {{ resume(()) }} }} in {{ run(f, h, v) }} }}"
        )
    } else {
        format!("fn mid{params} {{ {code} }}")
    };
    let text = format!("{HEAD}{mid}\nfn main() / async, fail {{ {main} }}\n");
    (text, format!("depth {depth}"))
}

/// The program of `seed` with functions that call each other, and its kind.
fn program_of_callees(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let kind = rng.pick(&[0, 0, 0, 1, 2, 3, 4, 4, 5]);
    let callees = 2 + rng.below(2);
    let mut text = HEAD.to_string();
    for m in 0..callees {
        let depth = u32::try_from(rng.below(2)).unwrap();
        let mut body = Body {
            rng: &mut rng,
            names: 0,
            pushes: kind == 2 || kind == 4,
            performs: false,
            callees,
        };
        let have = ["f".to_string(), "h".to_string()];
        // The part before the test of `n` runs in each call.
        let first = if body.rng.chance(40) {
            let callees = std::mem::take(&mut body.callees);
            let first = body.block(depth, &have);
            body.callees = callees;
            first
        } else {
            "()".to_string()
        };
        let code = body.block(depth, &have);
        let _ = writeln!(
            text,
            "fn m{m}(f: fn(), h: fn(), v: &Vec<u64>, n: u64) / async, fail, mut(v) {{ {first}; if n > 0 {{ {code} }} }}"
        );
    }
    let main = MAINS[kind].replace("mid(", "m0(").replace("&z)", "&z, 3)");
    let main = main.replace("&w)", "&w, 3)");
    let _ = writeln!(text, "fn main() / async, fail {{ {main} }}");
    (text, format!("callees {callees}"))
}

#[test]
fn callbacks_of_functions_that_call_each_other_have_no_accepted_fault() {
    let results = outcomes("CALLEE_TURNS", 1000, program_of_callees);
    assert_faults("CALLEE_TURNS", &results);
    // The checker accepts a good part of the programs.
    let accepted = results.iter().filter(|(_, o)| !o.rejected).count();
    assert!(accepted * 8 > results.len(), "accepted: {accepted}");
}

#[test]
fn callbacks_that_that_run_by_turns_have_no_accepted_fault() {
    let results = outcomes("CALLBACK_TURNS", 2000, program);
    assert_faults("CALLBACK_TURNS", &results);
    // The checker accepts a good part of the programs.
    let accepted = results.iter().filter(|(_, o)| !o.rejected).count();
    assert!(accepted * 5 > results.len(), "accepted: {accepted}");
}

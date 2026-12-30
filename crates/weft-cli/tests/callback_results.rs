//! A differential test of the checker for the results of callbacks (hole hunt
//! round 31).
//!
//! A function gets callbacks that give back references, function values that
//! give back references, or both in one tuple. It uses these results next to
//! other code: runs of other callbacks, changes through a reference parameter,
//! and tasks. The function does not know where a result points, and the caller
//! does not know what the function does. So the checker needs the summary of
//! the function.
//!
//! Some programs put the statements into a closure that the function gives
//! back, into a second function on the way, or into a closure of `main`.
//!
//! `CALLBACK_RESULTS_FROM` and `CALLBACK_RESULTS_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes, Rng};
use std::fmt::Write as _;

/// The callees of each program.
const HEAD: &str = "effect Say { fn say() }
fn call(f: fn()) { f() }
fn yes() -> bool { true }
";

/// A callback with a result: its type, the result of a run (`@` is the name of
/// the parameter), a value (`P` is the place), and true if the result is a
/// reference to the vector.
type Shape = (&'static str, &'static str, &'static str, bool);

/// The callbacks.
const SHAPES: [Shape; 10] = [
    ("fn() -> &Vec<u64>", "@()", "|| &P", true),
    ("fn() -> &u64", "@()", "|| &P[0]", false),
    (
        "fn() -> fn() -> &Vec<u64>",
        "{ let q = @(); q() }",
        "|| || &P",
        true,
    ),
    (
        "fn() -> fn() -> &u64",
        "{ let q = @(); q() }",
        "|| || &P[0]",
        false,
    ),
    ("fn() -> (fn(), &Vec<u64>)", "@().1", "|| (|| (), &P)", true),
    ("fn() -> (fn(), &u64)", "@().1", "|| (|| (), &P[0])", false),
    (
        "fn() -> Vec<&Vec<u64>>",
        "{ let q = @(); q[0] }",
        "|| [&P]",
        true,
    ),
    (
        "fn(&Vec<u64>) -> &Vec<u64>",
        "@(&own)",
        "|z: &Vec<u64>| &P",
        true,
    ),
    (
        "fn(&Vec<u64>) -> &u64",
        "@(&own)",
        "|z: &Vec<u64>| &P[0]",
        false,
    ),
    (
        "fn() -> fn(&Vec<u64>) -> &Vec<u64>",
        "{ let q = @(); q(&own) }",
        "|| |z: &Vec<u64>| &P",
        true,
    ),
];

/// The callbacks with no result.
const RUNS: [&str; 5] = [
    "|| P.push(1)",
    "|| P.clear()",
    "|| print(P.len())",
    "|| print(c)",
    "|| { let e = P.get(0); print(e) }",
];

/// The statements of one function.
struct Body {
    rng: Rng,
    /// The results that the function can use, with the kind of [`Shape`].
    results: Vec<(String, bool)>,
    /// The function has a parameter `h: fn()`, `u: &Vec<u64>`, `p: fn(&u64)`.
    has: [bool; 3],
    /// The function performs `say`.
    says: bool,
    /// The number of the next variable.
    next: usize,
}

/// The variables that hold a reference, with the kind of [`Shape`].
type Live = Vec<(String, bool)>;

impl Body {
    /// A use of variable `r`.
    fn using(&mut self, (r, whole): &(String, bool)) -> String {
        if !whole {
            let give = self.has[2] && self.rng.chance(50);
            return format!("{}({r})", if give { "p" } else { "print" });
        }
        let text = self.rng.pick(&[
            "@.push(1)",
            "@.clear()",
            "@.push(1)",
            "print(@.len())",
            "print(@[0])",
            "{ let e = @.get(0); print(e) }",
        ]);
        text.replace('@', r)
    }

    /// A statement at depth `depth`, in a scope `s` with `scope`.
    fn statement(&mut self, depth: usize, scope: bool, live: &mut Live) -> String {
        let (result, whole) = self.rng.pick(&self.results.clone());
        let name = format!("r{}", self.next);
        self.next += 1;
        let one = (name.clone(), whole);
        match self.rng.below(100) {
            0..28 => {
                live.push(one);
                format!("let {name} = {result}")
            }
            28..55 if !live.is_empty() => {
                let v = self.rng.pick(live);
                self.using(&v)
            }
            55..68 => format!("{{ let {name} = {result}; {} }}", self.using(&one)),
            68..80 if self.has[0] => "h()".to_string(),
            80..84 if self.says && depth == 0 => "say()".to_string(),
            84..87 if self.has[1] => {
                live.push((name.clone(), false));
                format!("let {name} = u.get(0)")
            }
            87..92 if self.has[1] => self.using(&("u".to_string(), true)),
            92..100 if depth < 2 => {
                let mut inner = live.clone();
                let n = 1 + self.rng.below(2);
                let body = self.list(n, depth + 1, false, &mut inner);
                let form = if scope && depth == 0 {
                    "s.spawn(|| { @; () })"
                } else {
                    self.rng
                        .pick(&["{ @; () }", "call(|| { @; () })", "if yes() { @; () }"])
                };
                form.replace('@', &body)
            }
            _ => "print(0)".to_string(),
        }
    }

    /// `count` statements.
    fn list(&mut self, count: usize, depth: usize, scope: bool, live: &mut Live) -> String {
        let all: Vec<String> = (0..count)
            .map(|_| self.statement(depth, scope, live))
            .collect();
        all.join("; ")
    }

    /// The statements of the function.
    fn text(&mut self) -> String {
        let mut live = Live::new();
        let mut out = vec!["let own = [7]".to_string()];
        if self.rng.chance(30) {
            out.push(self.statement(3, false, &mut live));
        }
        if !self.says && self.rng.chance(50) {
            let n = 2 + self.rng.below(3);
            let inner = self.list(n, 0, true, &mut live.clone());
            out.push(format!("scope {{ s => {inner}; () }}"));
            if self.rng.chance(40) {
                out.push(self.statement(3, false, &mut live));
            }
        } else {
            let n = 2 + self.rng.below(4);
            out.push(self.list(n, 0, false, &mut live));
        }
        out.push("()".to_string());
        out.join("; ")
    }
}

/// The program of `seed` and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let says = rng.chance(15);
    // The name, the type and the value of each parameter.
    let mut params: Vec<(&str, &str, &str)> = Vec::new();
    let mut results = Vec::new();
    for (name, percent) in [("m", 100), ("n", 45)] {
        if rng.chance(percent) {
            let (ty, run, value, whole) = rng.pick(&SHAPES);
            params.push((name, ty, value));
            results.push((run.replace('@', name), whole));
        }
    }
    let has = [rng.chance(55), rng.chance(55), rng.chance(20)];
    if has[0] {
        params.push(("h", "fn()", rng.pick(&RUNS)));
    }
    if has[1] {
        params.push(("u", "&Vec<u64>", "&P"));
    }
    if has[2] {
        let value = rng.pick(&["|r| print(r)", "|r| { P.clear(); print(r) }"]);
        params.push(("p", "fn(&u64)", value));
    }
    let body = Body {
        rng: Rng(rng.below(1 << 30) as u64),
        results,
        has,
        says,
        next: 0,
    }
    .text();
    let values: Vec<String> = params
        .iter()
        .map(|x| x.2.replace('P', if rng.chance(85) { "w" } else { "x" }))
        .collect();
    let list: Vec<String> = params.iter().map(|x| format!("{}: {}", x.0, x.1)).collect();
    let list = list.join(", ");
    let names: Vec<&str> = params.iter().map(|x| x.0).collect();
    let row = if says { " / Say" } else { "" };
    let args = values.join(", ");
    let mut text = HEAD.to_string();
    let (kind, run) = match rng.below(100) {
        0..50 => {
            let _ = writeln!(text, "fn g({list}){row} {{ {body} }}");
            ("a function", format!("g({args})"))
        }
        50..70 => {
            let _ = writeln!(text, "fn mk({list}) -> fn(){row} {{ || {{ {body} }} }}");
            ("a made closure", format!("let z = mk({args}); z()"))
        }
        70..85 => {
            let _ = writeln!(text, "fn g({list}){row} {{ {body} }}");
            let _ = writeln!(text, "fn up({list}){row} {{ g({}) }}", names.join(", "));
            ("two functions", format!("up({args})"))
        }
        _ => {
            let lets: Vec<String> = names
                .iter()
                .zip(&values)
                .map(|(n, v)| format!("let {n} = {v}; "))
                .collect();
            (
                "a closure of main",
                format!("{}let z = || {{ {body} }}; z()", lets.concat()),
            )
        }
    };
    let run = if says {
        let change = rng.pick(&["w.clear();", "w.push(1);", "print(w[0]);", ""]);
        format!("handle Say {{ fn say() {{ {change} resume(()) }} }} in {{ {run} }}")
    } else {
        run
    };
    let _ = writeln!(
        text,
        "fn main() {{ let w = [1, 2]; let x = [3, 4]; let c = 5; {run}; print(w.len()) }}"
    );
    if std::env::var_os("CALLBACK_RESULTS_PRINT").is_some() {
        eprintln!("{text}");
    }
    (text, kind.to_string())
}

#[test]
fn a_result_of_a_callback_keeps_its_place() {
    let results = outcomes("CALLBACK_RESULTS", 3000, program);
    assert_sound("CALLBACK_RESULTS", &results);
    // The programs are not all clean and not all wrong.
    let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
    let accepted = results.iter().filter(|(_, o)| !o.rejected).count();
    assert!(faults * 50 > results.len(), "{faults} faults");
    assert!(accepted * 4 > results.len(), "{accepted} accepted");
}

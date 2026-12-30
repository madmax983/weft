//! A differential test of the checker for values that a callee runs as a task
//! while other code runs.
//!
//! Each program has two objects and two or three closures that read or write
//! them. Callees that the test makes run the closures as tasks, in clauses of
//! handlers, in closures and in other callees. A clause that runs while a task
//! of a callee runs, and a task that runs a closure with a new value of a
//! capture, must not race with no error of the checker (W0405).
//!
//! `CALLEE_TASKS_FROM` and `CALLEE_TASKS_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types and the effects of each program.
const HEAD: &str = "struct C { k: u64 }
effect N { fn n(k: u64) -> u64 }
effect M { fn m(k: u64) -> u64 }
";

/// The closures over the two objects.
const VALUES: [&str; 6] = [
    "|| print(c.k)",
    "|| print(c.k)",
    "|| c.k += 1",
    "|| print(7)",
    "|| print(e.k)",
    "|| e.k += 1",
];

/// Makes the parts of one program.
struct Writer<'a> {
    /// The source of random numbers.
    rng: &'a mut Rng,
    /// The number of the last new name.
    made: usize,
    /// The callees.
    items: Vec<String>,
}

impl Writer<'_> {
    /// A new name with the prefix `prefix`.
    fn name(&mut self, prefix: &str) -> String {
        self.made += 1;
        format!("{prefix}{}", self.made)
    }

    /// One or two statements that use the function values `fns`. Code of a
    /// task (`task`) performs no operation.
    fn body(&mut self, fns: &[&str], depth: usize, task: bool) -> String {
        let count = self.rng.pick(&[1, 1, 2]);
        let parts: Vec<String> = (0..count).map(|_| self.stmt(fns, depth, task)).collect();
        parts.join("; ")
    }

    /// A new callee with two function parameters.
    fn callee(&mut self, depth: usize, task: bool) -> String {
        let name = self.name("h");
        let body = self.body(&["f", "g"], depth, task);
        self.items.push(format!(
            "fn {name}(f: fn(), g: fn()) {{ let c0 = true; {body} }}\n"
        ));
        name
    }

    /// The code of a clause.
    fn clause(&mut self, fns: &[&str], depth: usize, task: bool) -> String {
        let before = if self.rng.chance(70) {
            format!("{}; ", self.stmt(fns, depth, task))
        } else {
            String::new()
        };
        if self.rng.chance(7) {
            return format!("{before}()");
        }
        if self.rng.chance(20) {
            let after = self.stmt(fns, depth, task);
            return format!("{before}resume(1); {after}");
        }
        format!("{before}resume(1)")
    }

    /// One statement.
    fn stmt(&mut self, fns: &[&str], depth: usize, task: bool) -> String {
        let kind = self.rng.below(if depth > 3 { 5 } else { 20 });
        let next = depth + 1;
        let f = self.rng.pick(fns);
        match kind {
            0..=2 => format!("{f}()"),
            3 | 4 if task => format!("{f}()"),
            3 | 4 => self.rng.pick(&["print(n(1))", "print(m(1))"]).to_string(),
            5..=7 => {
                let body = self.body(fns, next, task);
                format!("scope {{ s => s.spawn({f}); {body}; () }}")
            }
            8 => {
                let j = self.name("j");
                let (a, b) = (self.body(fns, next, task), self.body(fns, next, task));
                format!("scope {{ s => let {j} = s.spawn({f}); {a}; {j}.join(); {b}; () }}")
            }
            9..=11 => {
                let head = self
                    .rng
                    .pick(&["N { fn n(k)", "N { fn n(k)", "M { fn m(k)"]);
                let clause = self.clause(fns, next, task);
                let body = self.body(fns, next, false);
                format!("handle {head} {{ {clause} }} }} in {{ {body}; () }}")
            }
            12..=14 => {
                let g = self.rng.pick(fns);
                format!("{}({f}, {g})", self.callee(next, task))
            }
            15 => {
                let (g, h) = (self.name("g"), self.callee(next, task));
                let body = self.body(fns, next, task);
                format!("let {g} = || {{ {body}; () }}; {h}({g}, {f})")
            }
            16 => {
                let (h, body) = (self.callee(next, task), self.body(fns, next, task));
                format!("{h}(|| {{ {body}; () }}, {f})")
            }
            17 => format!("if c0 {{ {} }}", self.body(fns, next, task)),
            18 => {
                let (a, b) = (self.body(fns, next, true), self.body(fns, next, task));
                format!("scope {{ s => s.spawn(|| {{ {a}; () }}); {b}; () }}")
            }
            _ => {
                let (g, new) = (self.name("g"), self.rng.pick(fns));
                format!("let {g} = {f}; {g} = {new}; {g}()")
            }
        }
    }
}

/// The program of `seed` and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let mut writer = Writer {
        rng: &mut rng,
        made: 0,
        items: Vec::new(),
    };
    let mut body = Vec::new();
    for x in ["x", "y"] {
        body.push(format!("  let {x} = {}\n", writer.rng.pick(&VALUES)));
    }
    let mut fns = vec!["x", "y"];
    if writer.rng.chance(40) {
        body.push(format!("  let z = || {}()\n", writer.rng.pick(&fns)));
        fns.push("z");
    }
    let rebinds = writer.rng.chance(30);
    if rebinds {
        // A task gives a captured variable a new closure (issue #78).
        let (x, new) = (writer.rng.pick(&["x", "y"]), writer.rng.pick(&VALUES));
        let (run, rest) = (writer.rng.pick(&fns), writer.body(&fns, 1, false));
        body.push(format!(
            "  scope {{ s => s.spawn(|| {{ {x} = {new}; {run}() }}); {rest}; () }}\n"
        ));
    }
    body.push(format!("  {}\n", writer.body(&fns, 0, false)));
    let kind = if rebinds { "a new value" } else { "calls" };
    let text = format!(
        "{HEAD}{}fn go() {{\n  let c0 = true; let c = C {{ k: 0 }}; let e = C {{ k: 0 }}\n{}}}\n\
         fn main() {{ handle M {{ fn m(k) {{ resume(4) }} }} in {{ \
         handle N {{ fn n(k) {{ resume(4) }} }} in {{ go() }} }} }}\n",
        writer.items.concat(),
        body.concat()
    );
    (text, kind.to_string())
}

#[test]
fn a_race_with_a_task_of_a_callee_is_an_error() {
    let results = outcomes("CALLEE_TASKS", 2500, program);
    assert_faults("CALLEE_TASKS", &results);
}

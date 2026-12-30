//! A differential test of the checker for handlers that run after, or while,
//! code runs a function value.
//!
//! The first test makes programs where a callee runs its parameter and then
//! aborts, performs, or runs out of time (`fn h(f: fn()) { f(); may(1) }`).
//! The clause, and the code after the `handle`, read references that the run
//! changed. The second test makes programs where a callee or a callback starts
//! a task, and the clause of an operation uses the places of the task. A read
//! of a gone place, and a data race, must be an error of the checker.
//!
//! `RUN_ABORTS_FROM`, `RUN_ABORTS_COUNT`, `RUN_TASKS_FROM` and
//! `RUN_TASKS_COUNT` select other seeds (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, outcomes_with, Rng};

/// The effects and the fixed functions of each program.
const HEAD: &str = r#"effect N { fn n(k: u64) -> u64 }
effect Q { fn q(k: u64) -> u64 }
fn may(k: u64) / fail { if k == 1 { fail("x") } }
fn grow(x: &Vec<u64>) / mut(x) { x.push(1); x.push(2) }
"#;

/// The bodies of the callees of the first test: each one runs `f`.
const ABORTS: [&str; 20] = [
    "f(); may(1)",
    "f(); may(0)",
    "with_timeout(5.ms, f)",
    "with_timeout(5.ms, || { f(); sleep(9.ms) })",
    "f(); print(n(1))",
    "f(); sleep(9.ms)",
    "f()",
    "f(); f()",
    "may(0); f(); may(1)",
    "let q = f; q(); may(1)",
    "print(n(1)); f(); print(n(2))",
    "with_timeout(5.ms, f); may(1)",
    "if true { f() }; may(1)",
    "for i in 0..2 { f(); may(i) }",
    "let g = || f(); g(); may(1)",
    "scope { s => let t = s.spawn(f); t.join() }; may(1)",
    "scope { s => let t = s.spawn(f); may(1); t.join() }",
    "handle Fail { fn fail(m) { f(); print(4) } } in { may(1) }; may(1)",
    "handle N { fn n(k) { f(); resume(2) } } in { print(n(1)) }; may(1)",
    "let l: Vec<fn()> = [f]; let q = l[0]; q(); may(1)",
];

/// The bodies of the callees of the second test that run `f`.
const RUNS: [&str; 12] = [
    "f()",
    "f(); print(n(1))",
    "print(n(1)); f()",
    "f(); may(1)",
    "if true { f() }; print(n(1))",
    "let g = || f(); g()",
    "f(); f()",
    "let l: Vec<fn()> = [f]; let g = l[0]; g(); print(n(1))",
    "handle Fail { fn fail(m) { print(1) } } in { f() }",
    "handle Fail { fn fail(m) { f() } } in { may(1) }",
    "handle N { fn n(k) { f(); resume(1) } } in { print(n(1)) }",
    "with_timeout(9.ms, f)",
];

/// The bodies of the callees of the second test that run `f` as a task.
const TASKS: [&str; 6] = [
    "scope { s => let t = s.spawn(f); print(n(1)); t.join() }",
    "scope { s => let t = s.spawn(f); may(1); t.join() }",
    "scope { s => let t = s.spawn(f); t.join(); print(n(1)) }",
    "scope { s => let t = s.spawn(f); sleep(1.ms); print(q(1)); t.join() }",
    "scope { s => let t = s.spawn(f) }; print(n(1))",
    "scope { s => let t = s.spawn(|| { sleep(1.ms); f() }); print(n(1)); t.join() }",
];

/// The bodies of the callees of the second test with two parameters.
const PAIRS: [&str; 5] = [
    "scope { s => let t = s.spawn(f); g(); t.join() }",
    "f(); g()",
    "scope { s => let t = s.spawn(f); t.join(); g() }",
    "scope { s => let t = s.spawn(f); let t2 = s.spawn(g); print(n(1)); t.join(); t2.join() }",
    "if true { f() } else { g() }; print(n(1))",
];

/// The writer of the statements.
struct Writer<'a> {
    rng: &'a mut Rng,
    /// The number of names made.
    made: usize,
    /// The functions that the statements call.
    items: Vec<String>,
    /// The code is in a function that gets the lists by reference.
    by_ref: bool,
}

impl Writer<'_> {
    /// A new name that starts with `stem`.
    fn name(&mut self, stem: &str) -> String {
        self.made += 1;
        format!("{stem}{}", self.made)
    }

    /// One of `all`.
    fn one(&mut self, all: &[&str]) -> String {
        self.rng.pick(all).to_string()
    }

    /// `min` to `max` statements that `stmt` makes.
    fn some(
        &mut self,
        (min, max): (usize, usize),
        mut stmt: impl FnMut(&mut Self) -> String,
    ) -> String {
        let count = min + self.rng.below(max - min + 1);
        let all: Vec<String> = (0..count).map(|_| stmt(self)).collect();
        all.join("; ")
    }

    /// A new function that takes the functions `params` and has the body
    /// `body`.
    fn callee(&mut self, params: &str, body: &str) -> String {
        let name = self.name("h");
        self.items
            .push(format!("fn {name}({params}) {{ {body} }}\n"));
        name
    }
}

/// The statements of the first test: references `e0`, `e1`, a closure `k0`
/// and the lists `v`, `w`; `z` never changes.
impl Writer<'_> {
    /// A read of a reference, of the closure, or of a list.
    fn read(&mut self) -> String {
        self.one(&[
            "print(e0)",
            "print(e1)",
            "print(e0)",
            "print(e1)",
            "k0()",
            "print(v.len())",
        ])
    }

    /// A change of a list, or a new value of a reference or of the closure.
    fn change(&mut self) -> String {
        let x = self.one(&["v", "w"]);
        let e = self.one(&["e0", "e1"]);
        self.rng.pick(&[
            format!("{x}.clear()"),
            format!("{x}.push(7)"),
            format!("{x} = [8, 9]"),
            format!("{e} = &{x}[0]"),
            format!("k0 = || print({x}[0])"),
            "k0 = || print(3)".to_string(),
            "e0 = e1".to_string(),
            format!("grow(&{x})"),
        ])
    }

    /// The code of a clause.
    fn clause(&mut self) -> String {
        self.some((1, 2), |w| {
            if w.rng.chance(67) {
                w.read()
            } else {
                w.change()
            }
        })
    }

    /// An operation, an abort or a wait.
    fn act(&mut self) -> String {
        self.one(&[
            "may(1)",
            "may(0)",
            "sleep(1.ms)",
            "sleep(9.ms)",
            "sleep(9.ms)",
            "print(n(1))",
            "print(n(2))",
        ])
    }

    /// A local, and a reference or the closure that gets a place in it.
    fn local(&mut self) -> String {
        let l = self.name("l");
        let to = self.rng.pick(&[
            format!("e0 = &{l}[0]"),
            format!("e1 = &{l}[0]"),
            format!("k0 = || print({l}[0])"),
        ]);
        format!("let {l} = [5, 6]; {to}")
    }

    /// A statement at depth `d`.
    fn stmt(&mut self, d: usize) -> String {
        match self.rng.below(100) {
            0..=24 => self.act(),
            25..=41 => self.change(),
            42..=54 => self.local(),
            55..=62 => self.read(),
            63..=67 => format!("{{ {} }}", self.block(d + 1, 2)),
            68..=71 => format!("if c {{ {} }}", self.block(d + 1, 2)),
            72..=75 => format!("for i in 0..2 {{ {} }}", self.block(d + 1, 2)),
            _ if d > 2 => self.act(),
            76..=94 => self.run(d),
            95..=97 => self.handle(d),
            _ => format!("scope {{ s => {} }}", self.block(d + 1, 2)),
        }
    }

    /// One to `max` statements.
    fn block(&mut self, d: usize, max: usize) -> String {
        self.some((1, max), |w| w.stmt(d))
    }

    /// A call that runs a closure.
    fn run(&mut self, d: usize) -> String {
        let arg = format!("|| {{ {} }}", self.block(d + 1, 3));
        if self.rng.chance(35) {
            return format!("with_timeout(5.ms, {arg})");
        }
        let body = self.one(&ABORTS);
        let h = self.callee("f: fn()", &body);
        if self.rng.chance(25) {
            let g = self.name("g");
            return format!("let {g} = {arg}; {h}({g})");
        }
        format!("{h}({arg})")
    }

    /// A `handle`. The handled body often ends with new values for the
    /// references: then only an abort keeps the old ones.
    fn handle(&mut self, d: usize) -> String {
        match self.rng.below(100) {
            0..=79 => {
                let mut new = vec!["e0 = &z[0]", "e1 = &z[0]", "k0 = || print(3)"];
                if self.rng.chance(30) {
                    new.remove(self.rng.below(3));
                }
                let clause = if self.rng.chance(50) {
                    self.clause()
                } else {
                    String::new()
                };
                format!(
                    "handle Fail {{ fn fail(m) {{ {clause} }} }} in {{ {}; {} }}; {}",
                    self.block(d + 1, 2),
                    new.join("; "),
                    self.read()
                )
            }
            80..=84 => format!(
                "handle Fail {{ fn fail(m) {{ {} }} }} in {{ {} }}",
                self.clause(),
                self.block(d + 1, 4)
            ),
            _ => {
                let c = self.clause();
                let clause = match self.rng.below(4) {
                    0 => format!("{c}; resume(1)"),
                    1 => format!("{c}; resume(1); {}", self.read()),
                    2 => c,
                    _ => format!("resume(1); {c}"),
                };
                format!(
                    "handle N {{ fn n(k) {{ {clause} }} }} in {{ {} }}",
                    self.block(d + 1, 4)
                )
            }
        }
    }
}

/// The statements of the second test: the lists `v`, `w` and `u`.
impl Writer<'_> {
    /// An access of a list.
    fn access(&mut self) -> String {
        let x = self.one(&["v", "w", "u"]);
        self.rng.pick(&[
            format!("print({x}[0])"),
            format!("print({x}.len())"),
            format!("{x}.push(1)"),
            format!("{x}[0] = 5"),
        ])
    }

    /// The code of a task.
    fn task(&mut self) -> String {
        let code = self.some((1, 2), |w| {
            if w.rng.chance(67) {
                w.access()
            } else {
                "sleep(1.ms)".to_string()
            }
        });
        format!("|| {{ {code} }}")
    }

    /// One or two statements that start tasks, perform and access.
    fn task_block(&mut self, d: usize) -> String {
        self.some((1, 2), |w| w.task_stmt(d))
    }

    /// A statement at depth `d`.
    fn task_stmt(&mut self, d: usize) -> String {
        if d < 4 && self.rng.chance(20) {
            return self.item(d);
        }
        match self.rng.below(100) {
            0..=14 => self.access(),
            k if k < 40 || d > 3 => self.one(&[
                "print(n(1))",
                "print(n(2))",
                "may(1)",
                "may(0)",
                "sleep(1.ms)",
                "print(q(1))",
            ]),
            40..=84 => self.task_run(d),
            85..=92 => self.task_handle(d),
            _ => format!(
                "scope {{ s => let t = s.spawn({}); {}; t.join() }}",
                self.task(),
                self.task_block(d + 1)
            ),
        }
    }

    /// A call of a new function that gets the lists by reference. Two of them
    /// can be the same list.
    fn item(&mut self, d: usize) -> String {
        let name = self.name("p");
        let outer = std::mem::replace(&mut self.by_ref, true);
        let body = self.task_block(d + 1);
        self.by_ref = outer;
        self.items.push(format!(
            "fn {name}(v: &Vec<u64>, w: &Vec<u64>, u: &Vec<u64>) {{ {body} }}\n"
        ));
        let amp = if outer { "" } else { "&" };
        let w = if self.rng.chance(15) { "v" } else { "w" };
        format!("{name}({amp}v, {amp}{w}, {amp}u)")
    }

    /// A call that runs one or two closures.
    fn task_run(&mut self, d: usize) -> String {
        let (params, body) = match self.rng.below(10) {
            0..=3 => ("f: fn()", self.one(&RUNS)),
            4..=6 => ("f: fn()", self.one(&TASKS)),
            _ => ("f: fn(), g: fn()", self.one(&PAIRS)),
        };
        let h = self.callee(params, &body);
        let mut arg = || {
            if self.rng.chance(45) {
                self.task()
            } else {
                format!("|| {{ {} }}", self.task_block(d + 1))
            }
        };
        let first = arg();
        let rest = if params.contains("g:") {
            format!(", {}", arg())
        } else {
            String::new()
        };
        if self.rng.chance(20) {
            let g = self.name("g");
            return format!("let {g} = {first}; {h}({g}{rest})");
        }
        format!("{h}({first}{rest})")
    }

    /// A `handle` whose clause accesses a list.
    fn task_handle(&mut self, d: usize) -> String {
        let body = self.task_block(d + 1);
        let a = self.access();
        let head = match self.rng.below(10) {
            0..=2 => format!("Fail {{ fn fail(m) {{ {a} }} }}"),
            3..=7 => {
                let clause = self.rng.pick(&[
                    format!("{a}; resume(1)"),
                    format!("resume(1); {a}"),
                    a.clone(),
                    format!("sleep(2.ms); {a}; resume(1)"),
                ]);
                format!("N {{ fn n(k) {{ {clause} }} }}")
            }
            _ => {
                let ask = self.one(&["", "print(n(1)); "]);
                format!("Q {{ fn q(k) {{ {a}; {ask}resume(1) }} }}")
            }
        };
        format!("handle {head} in {{ {body} }}")
    }
}

/// The text of a program: `body` is the code of `go`, which `calls` runs in
/// handlers for each effect.
fn text(items: &str, params: &str, body: &str, calls: &[&str]) -> String {
    let mains: Vec<String> = calls
        .iter()
        .map(|c| {
            format!(
                "handle Q {{ fn q(k) {{ resume(3) }} }} in {{ \
                 handle Fail {{ fn fail(m) {{ print(9) }} }} in {{ \
                 handle N {{ fn n(k) {{ resume(4) }} }} in {{ {c} }} }} }}"
            )
        })
        .collect();
    format!(
        "{HEAD}{items}fn go({params}) {{\n\
         let v: Vec<u64> = [1, 2]; let w: Vec<u64> = [3, 4]; let u: Vec<u64> = [6]\n\
         {body}\n}}\nfn main() {{\n{}\n}}\n",
        mains.join("\n")
    )
}

/// The program of `seed` and its kind: one or two parts that `part` makes.
fn program(
    seed: u64,
    (params, calls): (&str, &[&str]),
    part: impl Fn(&mut Writer<'_>) -> String,
) -> (String, String) {
    let mut rng = Rng(seed);
    let mut writer = Writer {
        rng: &mut rng,
        made: 0,
        items: Vec::new(),
        by_ref: false,
    };
    let body = part(&mut writer);
    let kind = format!("{} functions", writer.items.len().min(3));
    (text(&writer.items.concat(), params, &body, calls), kind)
}

#[test]
fn a_read_after_a_run_that_aborts_is_an_error() {
    let calls: &[&str] = &["go(true)", "go(false)"];
    let results = outcomes("RUN_ABORTS", 8000, |seed| {
        program(seed, ("c: bool", calls), |w| {
            let body = w.some((1, 2), |w| w.handle(0));
            let end = w.some((1, 2), Writer::read);
            format!(
                "let z = [6]; let e0 = &v[0]; let e1 = &w[0]\n\
                 let k0: fn() = || print(v[1])\n{body}\n{end}"
            )
        })
    });
    assert_faults("RUN_ABORTS", &results);
}

#[test]
fn a_clause_that_races_with_a_task_of_a_callback_is_an_error() {
    let results = outcomes_with("RUN_TASKS", 8000, 3, |seed| {
        program(seed, ("", &["go()"]), |w| {
            let body = w.some((1, 2), |w| w.task_handle(0));
            format!("{body}\n{}", w.access())
        })
    });
    assert_faults("RUN_TASKS", &results);
}

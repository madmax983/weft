//! A differential test of the checker for tasks that start in a handler
//! clause, in a closure or in a callee, and for the operations that they and
//! the code beside them perform (hole hunt round 23).
//!
//! - The kind "operations": a task performs an operation. Its handler must be
//!   on the task, not on the task that starts it (W0314).
//! - The kind "waits": code starts a task and performs an operation of a
//!   handler of a caller. The clause of the caller runs while the task runs,
//!   so the two must not race (W0405).
//!
//! `CLAUSE_TASKS_FROM` and `CLAUSE_TASKS_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes_with, Rng};

/// The types, the effects and the plain callees of each program.
const HEAD: &str = "effect A { fn a(k: u64) -> u64 }
effect B { fn b(k: u64) -> u64 }
struct S { f: fn() }
fn ha() { print(a(1)) }
fn hb() { print(b(1)) }
fn hf() { fail(\"x\") }
fn call(f: fn()) { f() }
fn keep(f: fn()) -> fn() { f }
fn sp(f: fn()) { scope { s => let t = s.spawn(f); t.join(); () } }
fn fk(f: fn()) { fork(f, || print(2)); () }
fn beside(f: fn(), g: fn()) { scope { s => let t = s.spawn(|| f()); g(); t.join(); () } }
";

/// Makes the parts of one program.
struct Writer<'a> {
    /// The source of random numbers.
    rng: &'a mut Rng,
    /// The number of the last new name.
    made: usize,
    /// The callees.
    items: Vec<String>,
    /// True for the kind "waits".
    waits: bool,
}

impl Writer<'_> {
    /// A new name.
    fn name(&mut self) -> String {
        self.made += 1;
        format!("x{}", self.made)
    }

    /// The parameters of a callee, and the arguments that give them.
    const fn lists(&self) -> (&'static str, &'static str) {
        if self.waits {
            ("v: &Vec<u64>, w: &Vec<u64>", "v, w")
        } else {
            ("", "")
        }
    }

    /// An access of one of the two lists.
    fn access(&mut self) -> &'static str {
        self.rng.pick(&[
            "print(v[0])",
            "{ v[0] = 5 }",
            "{ v[0] = 5 }",
            "print(w[0])",
            "{ w[0] = 5 }",
            "print(0)",
        ])
    }

    /// Code with no code of its own in it.
    fn leaf(&mut self) -> String {
        let op = self.rng.pick(&["ha", "ha", "hb"]);
        if self.waits {
            let x = self.access();
            return match self.rng.below(6) {
                0 => format!("{op}()"),
                1 => format!("{x}; {op}()"),
                2 => format!("beside(|| {x}, {op})"),
                3 => format!("beside(|| {x}, || {op}())"),
                _ => format!("scope {{ s => let t = s.spawn(|| {x}); {op}(); t.join(); () }}"),
            };
        }
        match self.rng.below(7) {
            0 | 1 => format!("{op}()"),
            2 => format!("sp({op})"),
            3 => format!("fk({op})"),
            4 => format!("{{ fork({op}, || print(3)); () }}"),
            5 => format!("call({op})"),
            _ => format!("scope {{ s => let t = s.spawn({op}); t.join(); () }}"),
        }
    }

    /// Code with `depth` levels of closures, clauses and callees.
    fn code(&mut self, depth: usize) -> String {
        if depth == 0 {
            return self.leaf();
        }
        let b = self.code(depth - 1);
        let (params, args) = self.lists();
        match self.rng.below(14) {
            0 => format!("call(|| {{ {b} }})"),
            1 => {
                let c = self.name();
                format!("{{ let {c} = || {{ {b} }}; {c}() }}")
            }
            2 | 3 => {
                let f = self.name();
                self.items.push(format!("fn {f}({params}) {{ {b}; () }}\n"));
                self.rng
                    .pick(&["F(ARGS)", "call(|| F(ARGS))", "{ let c = || F(ARGS); c() }"])
                    .replace('F', &f)
                    .replace("ARGS", args)
            }
            4 => format!("handle A {{ fn a(k) {{ {b}; resume(1) }} }} in {{ ha() }}"),
            5 => format!("handle B {{ fn b(k) {{ resume(1); {b} }} }} in {{ hb(); () }}"),
            6 => format!("handle Fail {{ fn fail(m) {{ {b} }} }} in {{ hf() }}"),
            7 => format!("handle A {{ fn a(k) {{ {b} }} }} in {{ call(|| ha()) }}"),
            8 => format!("handle A {{ fn a(k) {{ resume(1) }} }} in {{ {b} }}"),
            9 => {
                let c = self.name();
                format!("{{ let {c} = S {{ f: || {{ {b} }} }}; let g = {c}.f; g() }}")
            }
            10 => {
                let c = self.name();
                format!("{{ let {c} = keep(|| {{ {b} }}); {c}() }}")
            }
            11 => {
                let f = self.name();
                let more = if params.is_empty() {
                    String::new()
                } else {
                    format!("{params}, ")
                };
                self.items
                    .push(format!("fn {f}({more}g: fn()) {{ {b}; g() }}\n"));
                let more = if args.is_empty() {
                    String::new()
                } else {
                    format!("{args}, ")
                };
                format!("{f}({more}|| {{ {} }})", self.leaf())
            }
            12 => format!("for i in 0..2 {{ {b} }}"),
            _ => format!("{{ {b}; {} }}", self.leaf()),
        }
    }
}

/// The program of `seed` and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let waits = rng.chance(60);
    let mut writer = Writer {
        rng: &mut rng,
        made: 0,
        items: Vec::new(),
        waits,
    };
    let depth = writer.rng.pick(&[1, 2, 2, 3]);
    let body = writer.code(depth);
    let (params, args) = writer.lists();
    let (a, b) = if waits {
        (writer.access(), writer.access())
    } else {
        ("print(4)", "print(5)")
    };
    let args = args.replace('v', "&v").replace('w', "&w");
    let text = format!(
        "{HEAD}{}fn go({params}) {{ {body}; () }}\n\
         fn main() {{\n  let v: Vec<u64> = [1]; let w: Vec<u64> = [2]\n  \
         handle A {{ fn a(k) {{ {a}; resume(4) }} }} in {{ \
         handle B {{ fn b(k) {{ {b}; resume(4) }} }} in {{ go({args}) }} }}\n  \
         print(v[0] + w[0])\n}}\n",
        writer.items.concat()
    );
    let kind = if waits { "waits" } else { "operations" };
    (text, kind.to_string())
}

#[test]
fn a_task_of_a_clause_keeps_its_effects() {
    let results = outcomes_with("CLAUSE_TASKS", 2500, 3, program);
    assert_faults("CLAUSE_TASKS", &results);
}

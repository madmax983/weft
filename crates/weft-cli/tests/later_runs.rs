//! A differential test of the checker for functions that run the code of
//! their caller again after a place that an earlier run got is gone.
//!
//! The code is a callback (`f(&b[0])`) or a clause of a handler
//! (`put(&b[0])`). It can keep the reference, and a later run (of the same
//! code, of another callback or of another clause) can use it. Between the
//! runs the function changes the list or its scope ends. A read of a freed
//! cell that the oracle finds must be an error of the checker.
//!
//! `LATER_RUNS_FROM` and `LATER_RUNS_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};
use std::fmt::Write as _;

/// The effect and the fixed functions of each program.
const HEAD: &str = r"effect K { fn put(x: &u64)
fn show() }
fn keeper(q: &u64) -> fn(&u64) { let s = q
|x: &u64| { print(s)
s = x } }
fn last(q: &u64) -> fn(&u64) { let s = q
|x: &u64| { s = x } }
fn pass(f: fn(&u64), x: &u64) { f(x) }
fn both(f: fn(&u64), g: fn(), x: &u64) { f(x)
g() }
fn rev(f: fn(&u64), g: fn(), x: &u64) { g()
f(x) }
fn thru(f: fn(&u64)) { let b = [7]
f(&b[0]) }
fn putl() / K { let b = [8]
put(&b[0]) }
";

/// The parameters of each random function.
const PARAMS: &str = "f: fn(&u64), g: fn(), h: fn(&u64) -> &u64, w: &Vec<u64>";

/// The writer of the random functions `t0`, `t1`, ...
struct Writer<'a> {
    rng: &'a mut Rng,
    /// The number of functions before this one.
    calls: usize,
    /// The number of names made.
    made: usize,
}

impl Writer<'_> {
    /// A new name that starts with `stem`.
    fn name(&mut self, stem: &str) -> String {
        self.made += 1;
        format!("{stem}{}", self.made)
    }

    /// A block of one to three statements. `lists` are the lists in scope.
    fn inner(&mut self, depth: usize, lists: &[String]) -> String {
        let count = 1 + self.rng.below(3);
        self.block(depth + 1, lists.to_vec(), count)
    }

    /// `count` statements.
    fn block(&mut self, depth: usize, mut lists: Vec<String>, count: usize) -> String {
        let lines: Vec<String> = (0..count).map(|_| self.stmt(depth, &mut lists)).collect();
        lines.join("\n")
    }

    /// A statement. A new list goes into `lists`.
    fn stmt(&mut self, depth: usize, lists: &mut Vec<String>) -> String {
        let at = self.rng.below(lists.len());
        let b = lists[at].clone();
        match self.rng.below(17) {
            0 | 1 => {
                let new = self.name("b");
                lists.push(new.clone());
                format!("let {new} = [{}]", 1 + self.rng.below(8))
            }
            2 | 3 => format!("f(&{b}[0])"),
            4 => "g()".to_string(),
            5 => format!("print(h(&{b}[0]))"),
            6 if b != "w" => format!("{b} = [{}]", 1 + self.rng.below(8)),
            7 => format!("{b}.push(5)"),
            8 => format!("put(&{b}[0])"),
            9 => "show()".to_string(),
            10 => match self.rng.below(3) {
                0 => format!("pass(f, &{b}[0])"),
                1 => format!("both(f, g, &{b}[0])"),
                _ => format!("rev(f, g, &{b}[0])"),
            },
            11 => self.rng.pick(&["thru(f)", "putl()"]).to_string(),
            12 if depth < 2 => {
                let i = self.name("i");
                format!("for {i} in 0..2 {{\n{}\n}}", self.inner(depth, lists))
            }
            13 if depth < 2 => {
                let least = self.rng.below(2);
                let body = self.inner(depth, lists);
                format!("if {b}.len() > {least} {{\n{body}\n}}")
            }
            14 if self.calls > 0 => format!("t{}(f, g, h, &{b})", self.rng.below(self.calls)),
            15 => {
                let c = self.name("c");
                format!("let {c} = |x: &u64| f(x)\n{c}(&{b}[0])")
            }
            16 if depth < 2 => format!("{{\n{}\n}}", self.inner(depth, lists)),
            _ => format!("print({b}.len())"),
        }
    }
}

/// The code that a program gives for each part. The first one of each list
/// keeps nothing.
const TAKERS: &[&str] = &[
    "|x: &u64| print(x)",
    "|x: &u64| { s = x }",
    "|x: &u64| { print(s)\ns = x }",
    "|x: &u64| { r = s\ns = x }",
    "|x: &u64| { r = x }",
    "|x: &u64| { if x > 4 { s = x } }",
    "|x: &u64| { l.push(x) }",
    "|x: &u64| { print(x)\nprint(s) }",
    "|x: &u64| k(x)",
    "keeper(&a[0])",
    "last(&a[0])",
    "k",
];
/// The number of `TAKERS` that do not use `k`, `keeper` or `last`.
const PLAIN_TAKERS: usize = 8;
const ACTORS: &[&str] = &[
    "|| {}",
    "|| print(s)",
    "|| { s = &a[0] }",
    "|| print(r)",
    "|| { r = s }",
    "|| { if l.len() > 0 { print(l[0]) } }",
    "|| { w.push(1) }",
    "|| { l.clear() }",
];
const GIVERS: &[&str] = &[
    "|x: &u64| x",
    "|x: &u64| { let o = s\ns = x\no }",
    "|x: &u64| s",
    "|x: &u64| { s = x\nx }",
    "|x: &u64| r",
];
const PUTS: &[&str] = &[
    "print(x)\nresume(())",
    "s = x\nresume(())",
    "print(s)\ns = x\nresume(())",
    "r = x\nresume(())",
    "r = s\ns = x\nresume(())",
    "l.push(x)\nresume(())",
    "resume(())\nprint(x)",
    "resume(())\nprint(s)",
    "resume(())\ns = x",
    "s = x\nresume(())\nprint(r)",
    "let o = s\nresume(())\nprint(o)",
];
const SHOWS: &[&str] = &[
    "resume(())",
    "print(s)\nresume(())",
    "print(r)\nresume(())",
    "r = s\nresume(())",
    "s = &a[0]\nresume(())",
    "w.push(1)\nresume(())",
    "resume(())\nprint(s)",
    "let o = s\nresume(())\nprint(o)",
    "resume(())\nw.push(1)",
    "resume(())\ns = &a[0]",
];

/// The program of `seed`, and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let calm = 10 * rng.below(10);
    let count = 1 + rng.below(3);
    let mut src = HEAD.to_string();
    for i in 0..count {
        let lines = 2 + rng.below(5);
        let mut writer = Writer {
            rng: &mut rng,
            calls: i,
            made: 0,
        };
        let body = writer.block(0, vec!["w".to_string()], lines);
        writeln!(src, "fn t{i}({PARAMS}) / mut(w), K {{\n{body}\n}}").unwrap();
    }
    let part = |rng: &mut Rng, all: &[&'static str]| {
        if rng.chance(calm) {
            all[0]
        } else {
            rng.pick(all)
        }
    };
    let k = rng.pick(&TAKERS[..PLAIN_TAKERS]);
    let mut calls = Vec::new();
    for _ in 0..=rng.below(2) {
        let to = if rng.chance(70) {
            count - 1
        } else {
            rng.below(count)
        };
        let args = [TAKERS, ACTORS, GIVERS].map(|all| part(&mut rng, all));
        let list = rng.pick(&["w", "w", "a"]);
        calls.push(format!("t{to}({}, &{list})", args.join(", ")));
        if rng.chance(20) {
            calls.push(format!("print({})", rng.pick(&["s", "r"])));
        }
    }
    let (put, show) = (part(&mut rng, PUTS), part(&mut rng, SHOWS));
    let end = rng.pick(&["()", "()", "()", "print(s)", "print(r)"]);
    writeln!(
        src,
        "fn main() {{\nlet a = [1]\nlet w = [6]\nlet s = &a[0]\nlet r = &a[0]\nlet l = Vec.new()\nl.push(&a[0])\nlet k = {k}\nhandle K {{ fn put(x) {{ {put} }}\nfn show() {{ {show} }} }} in {{\n{}\n}}\n{end}\n}}",
        calls.join("\n")
    )
    .unwrap();
    (src, format!("{count} functions"))
}

#[test]
fn a_fault_at_a_later_run_of_the_code_of_the_caller_is_an_error() {
    let results = outcomes("LATER_RUNS", 8000, program);
    assert_faults("LATER_RUNS", &results);
}

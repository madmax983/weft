//! A differential test of the checker for operations that a second `resume`
//! runs again (issue #76).
//!
//! Each program gives a value that code can use one time only (a `once`
//! closure or a linear value) to a clause, or to the code after a `multi`
//! operation. Callees that the test makes handle `multi` operations and
//! perform other operations after them. A clause that runs two times and uses
//! the value two times must be an error of the checker (W0302, W0502, W0503,
//! W0601, W0602).
//!
//! `REPEATED_OPERATIONS_FROM` and `REPEATED_OPERATIONS_COUNT` select other
//! seeds (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types, the effects and the fixed functions of each program.
const HEAD: &str = "linear struct Lk { id: u64 }
effect P { multi fn p() -> bool }
effect N { fn n(k: u64) -> u64 }
effect M { fn m(k: u64) -> u64 }
fn done(l: Lk) { let Lk(i) = l; print(i) }
fn take(v: Vec<u64>) { print(v.len()) }
fn call(f: fn()) { f() }
";

/// The clauses of the `multi` operation.
const PICKS: [&str; 4] = [
    "resume(true); resume(false)",
    "resume(true); resume(false)",
    "resume(true)",
    "if c0 { resume(true); () }; resume(false)",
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

    /// One or two statements. `picks` is true if a handler of the `multi`
    /// operation is around the code.
    fn body(&mut self, depth: usize, picks: bool) -> String {
        let count = self.rng.pick(&[1, 1, 2]);
        let parts: Vec<String> = (0..count).map(|_| self.stmt(depth, picks)).collect();
        parts.join("; ")
    }

    /// One statement.
    fn stmt(&mut self, depth: usize, picks: bool) -> String {
        let kind = self.rng.below(if depth > 3 { 6 } else { 17 });
        let next = depth + 1;
        match kind {
            3..=5 if picks => "if p() { print(1) }".to_string(),
            0..=5 => self.rng.pick(&["print(n(1))", "print(m(1))"]).to_string(),
            6..=8 => {
                let (clause, body) = (self.rng.pick(&PICKS), self.body(next, true));
                format!("handle P {{ fn p() {{ {clause} }} }} in {{ {body}; () }}")
            }
            9 | 10 => {
                let head = self.rng.pick(&["N { fn n(k)", "M { fn m(k)"]);
                let before = if self.rng.chance(60) {
                    format!("{}; ", self.stmt(next, false))
                } else {
                    String::new()
                };
                let body = self.body(next, picks);
                format!("handle {head} {{ {before}resume(1) }} }} in {{ {body}; () }}")
            }
            11 | 12 => {
                let name = self.name("h");
                let body = self.body(next, picks);
                self.items
                    .push(format!("fn {name}() {{ let c0 = true; {body} }}\n"));
                format!("{name}()")
            }
            13 => {
                let (a, b) = (self.body(next, picks), self.body(next, picks));
                format!("if c0 {{ {a} }} else {{ {b} }}")
            }
            14 => format!("call(|| {{ {}; () }})", self.body(next, picks)),
            15 => {
                let g = self.name("g");
                let (a, b) = (self.body(next, picks), self.body(next, picks));
                format!("let {g} = || {{ {a}; () }}; {b}; {g}()")
            }
            _ => format!("for i in 0..1 {{ {} }}", self.body(next, picks)),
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
    let (kind, made, used) = if writer.rng.chance(50) {
        ("a linear value", "let l = Lk { id: 1 }", "done(l)")
    } else {
        ("a once closure", "let v = [1]; let t = || take(v)", "t()")
    };
    let code = if writer.rng.chance(80) {
        let head = writer.rng.pick(&["N { fn n(k)", "M { fn m(k)"]);
        let body = writer.body(0, false);
        format!("handle {head} {{ {used}; resume(1) }} }} in {{ {body}; () }}")
    } else {
        let body = writer.body(1, true);
        format!("handle P {{ fn p() {{ resume(true); resume(false) }} }} in {{ {body}; {used} }}")
    };
    let text = format!(
        "{HEAD}{}fn go() {{\n  let c0 = true; {made}\n  {code}\n}}\n\
         fn main() {{ handle M {{ fn m(k) {{ resume(4) }} }} in {{ \
         handle N {{ fn n(k) {{ resume(4) }} }} in {{ go() }} }} }}\n",
        writer.items.concat()
    );
    (text, kind.to_string())
}

#[test]
fn a_value_that_a_second_resume_uses_again_is_an_error() {
    let results = outcomes("REPEATED_OPERATIONS", 8000, program);
    assert_faults("REPEATED_OPERATIONS", &results);
}

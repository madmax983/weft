//! A differential test of the checker for calls that run the clauses of more
//! than one handler.
//!
//! Each program has two or three local handlers around one call. The callees
//! that the test makes perform the effects in an order that the test selects:
//! in a branch, in a loop, in a clause, through a function value, before a
//! failure. The clauses move, read or bind again one value of the site. A
//! value that a run uses after an earlier run took it must be an error of the
//! checker.
//!
//! `TWO_HANDLERS_FROM` and `TWO_HANDLERS_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types and the fixed functions of each program.
const HEAD: &str = "effect A { fn a(k: u64) -> u64 }
effect C { fn c(k: u64) -> u64, fn d(k: u64) -> u64 }
linear struct Tx { id: u64 } on abort = commit
fn commit(t: Tx) { let Tx(id) = t; print(id) }
fn take(v: Vec<u64>) { print(v.len()) }
fn call(f: fn()) { f() }
fn twice(f: fn()) { f(); f() }
";

/// The operations.
const OPS: [&str; 4] = ["a(1)", "b(1)", "c(1)", "d(1)"];

/// The value of the site that the clauses use.
struct Kind {
    /// The name of the kind.
    name: &'static str,
    /// The code that makes the value `x`.
    made: &'static str,
    /// The moves.
    moves: &'static [&'static str],
    /// The reads.
    reads: &'static [&'static str],
    /// The new values.
    binds: &'static [&'static str],
}

const KINDS: [Kind; 5] = [
    Kind {
        name: "a linear value",
        made: "let x = Tx(1)",
        moves: &["commit(x)"],
        reads: &["print(x.id)"],
        binds: &["x = Tx(2)"],
    },
    Kind {
        name: "a list",
        made: "let x = [1]",
        moves: &["take(x)"],
        reads: &["print(x.len())"],
        binds: &["x = [3]"],
    },
    Kind {
        name: "a once closure",
        made: "let w = [1]; let x = || take(w)",
        moves: &["x()"],
        reads: &["x()"],
        binds: &["print(3)"],
    },
    Kind {
        name: "a linear option",
        made: "let x = Some(Tx(1))",
        moves: &["match x { Some(q) => commit(q), None => () }"],
        reads: &["print(1)"],
        binds: &["x = None", "x = Some(Tx(3))"],
    },
    Kind {
        name: "the parts of a tuple",
        made: "let x = ([1], [2])",
        moves: &["take(x.0)", "take(x.1)"],
        reads: &["print(x.0.len())", "print(x.1.len())"],
        binds: &["x = ([1], [2])", "x.0 = [4]"],
    },
];

/// Makes the parts of one program.
struct Writer<'a> {
    /// The source of random numbers.
    rng: &'a mut Rng,
    /// The value of the site.
    kind: &'static Kind,
    /// The operation of `B` is `multi`.
    multi: bool,
    /// The callees can fail.
    fails: bool,
}

impl Writer<'_> {
    /// A perform of one operation.
    fn perform(&mut self) -> String {
        format!("print({})", self.rng.pick(&OPS))
    }

    /// One or two statements of a callee. `fns` are the callees before it.
    fn body(&mut self, fns: &[String], depth: usize) -> String {
        let count = self.rng.pick(&[1, 1, 2]);
        let parts: Vec<String> = (0..count).map(|_| self.stmt(fns, depth)).collect();
        parts.join("; ")
    }

    /// One statement of a callee.
    fn stmt(&mut self, fns: &[String], depth: usize) -> String {
        if self.fails && self.rng.chance(12) {
            return self
                .rng
                .pick(&["if random() % 2 == 0 { fail(\"x\") }", "fail(\"y\")"])
                .to_string();
        }
        let next = depth + 1;
        match self.rng.below(if depth > 2 { 7 } else { 13 }) {
            7 => {
                let (x, y) = (self.body(fns, next), self.body(fns, next));
                format!("if random() % 2 == 0 {{ {x} }} else {{ {y} }}")
            }
            8 => format!("if random() % 2 == 0 {{ {} }}", self.body(fns, next)),
            9 | 10 if !fns.is_empty() => {
                let i = self.rng.below(fns.len());
                format!("{}()", fns.get(i).unwrap())
            }
            11 => format!("for i in 0..2 {{ {} }}", self.body(fns, next)),
            12 => {
                let head = self.rng.pick(&["A { fn a(k)", "B { fn b(k)"]);
                let (x, y) = (self.body(fns, next), self.body(fns, next));
                format!("handle {head} {{ {x}; resume(2) }} }} in {{ {y}; () }}")
            }
            _ => self.perform(),
        }
    }

    /// The code of a clause before or after its `resume`.
    fn act(&mut self) -> String {
        let kind = self.kind;
        match self.rng.below(9) {
            0 | 1 => self.rng.pick(kind.moves).to_string(),
            2 => self.rng.pick(kind.reads).to_string(),
            3 | 4 => {
                let (x, y) = (self.rng.pick(kind.moves), self.rng.pick(kind.binds));
                format!("{x}; {y}")
            }
            5 | 6 => {
                let x = if self.rng.chance(50) {
                    kind.moves
                } else {
                    kind.reads
                };
                format!("{}; {}", self.perform(), self.rng.pick(x))
            }
            7 => self.perform(),
            _ => "print(0)".to_string(),
        }
    }

    /// The clause of operation `op`.
    fn clause(&mut self, op: &str) -> String {
        let act = self.act();
        if self.rng.chance(12) {
            format!("fn {op}(k) {{ resume(1); {act} }}")
        } else if op == "b" && self.multi && self.rng.chance(70) {
            let more = self.act();
            format!("fn b(k) {{ {act}; resume(1); {more}; resume(2) }}")
        } else {
            format!("fn {op}(k) {{ {act}; resume(1) }}")
        }
    }

    /// The call of the callees `fns` in its handlers.
    fn site(&mut self, fns: &[String]) -> String {
        let (first, last) = (fns.first().unwrap(), fns.last().unwrap());
        let mut code = match self.rng.below(8) {
            0..=3 => format!("{last}()"),
            4 => format!("call(|| {{ {}; () }})", self.body(fns, 1)),
            5 => format!("{first}(); {last}()"),
            6 => format!("let f = || {{ {}; () }}; f()", self.body(fns, 1)),
            _ => format!("twice({last})"),
        };
        let mut effects = vec!["A", "B", "C"];
        if self.rng.chance(60) {
            effects.remove(self.rng.below(3));
        }
        if self.rng.chance(50) {
            effects.reverse();
        }
        for e in effects {
            code = self.handle(e, &code);
        }
        if self.fails {
            let act = self.act();
            code = format!("handle Fail {{ fn fail(m) {{ {act} }} }} in {{ {code}; () }}");
            if self.rng.chance(40) {
                code = self.handle("A", &code);
            }
        }
        code
    }

    /// A handler of effect `e` around `code`.
    fn handle(&mut self, e: &str, code: &str) -> String {
        let clauses = match e {
            "A" => self.clause("a"),
            "B" => self.clause("b"),
            _ => format!("{} {}", self.clause("c"), self.clause("d")),
        };
        format!("handle {e} {{ {clauses} }} in {{ {code}; () }}")
    }
}

/// The program of `seed` and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let kind = KINDS.get(rng.below(KINDS.len())).unwrap();
    let (multi, fails) = (rng.chance(25), rng.chance(35));
    let mut writer = Writer {
        rng: &mut rng,
        kind,
        multi,
        fails,
    };
    let (mut fns, mut items) = (Vec::new(), Vec::new());
    for i in 0..writer.rng.pick(&[1, 2, 3]) {
        let body = writer.body(&fns, 0);
        items.push(format!("fn h{i}() {{ {body}; () }}\n"));
        fns.push(format!("h{i}"));
    }
    let code = writer.site(&fns);
    let end = match writer.rng.below(5) {
        0 => writer.rng.pick(kind.moves),
        1 => writer.rng.pick(kind.reads),
        _ => "print(5)",
    };
    let how = if multi { "multi " } else { "" };
    let text = format!(
        "{HEAD}effect B {{ {how}fn b(k: u64) -> u64 }}\n{}fn go() {{\n  {}\n  {code}\n  {end}\n}}\n\
         fn main() {{ handle Fail {{ fn fail(m) {{ print(m) }} }} in {{ \
         handle A {{ fn a(k) {{ resume(4) }} }} in {{ handle B {{ fn b(k) {{ resume(4) }} }} in {{ \
         handle C {{ fn c(k) {{ resume(4) }} fn d(k) {{ resume(5) }} }} in {{ go() }} }} }} }} }}\n",
        items.concat(),
        kind.made
    );
    (text, kind.name.to_string())
}

#[test]
fn a_value_that_an_earlier_clause_took_is_an_error() {
    let results = outcomes("TWO_HANDLERS", 8000, program);
    assert_faults("TWO_HANDLERS", &results);
}

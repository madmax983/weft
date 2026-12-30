//! A differential test of the checker for changes on the path of a failure.
//!
//! Each program nests `handle`, `scope`, closures, branches and loops. The
//! code in them puts a reference into a list in a variable or in a part of a
//! variable, changes the list, and fails. A failure leaves the code at each
//! place: the handled body, a clause before or after its `resume`, a scope
//! body. A reference that a run reads after the change must be an error of
//! the checker, and also a value that a run uses after the code moved it, or
//! a linear value that a failure loses.
//!
//! `FAILURE_PATHS_FROM` and `FAILURE_PATHS_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types and the functions of each program.
const HEAD: &str = "effect A { fn a(k: u64) -> u64 }
effect B { fn b(k: u64) -> u64 }
struct H<T> { r: T, n: u64 }
linear struct Tx { id: u64 } on abort = commit
fn commit(t: Tx) { let Tx(id) = t; print(id) }
fn take(v: Vec<u64>) { print(v.len()) }
fn call(f: fn()) { f() }
fn ha() { print(a(1)); () }
fn hb() { print(b(1)); () }
fn hab() { if random() % 2 == 0 { print(a(1)) }; print(b(1)); () }
fn hf() { if random() % 2 == 0 { fail(\"h\") }; () }
";

/// The value of the site that the code uses.
struct Kind {
    /// The name of the kind.
    name: &'static str,
    /// The code that makes the value.
    made: &'static str,
    /// The changes of the value or of its list.
    changes: &'static [&'static str],
    /// The reads.
    read: &'static str,
    /// The new values: a value that the changes end, and others.
    binds: &'static [&'static str],
    /// The code at the end of the site.
    end: &'static str,
}

/// The changes of the list `u`.
const CHANGES: &[&str] = &["u.clear()", "u.push(1)", "u = [6]"];

const KINDS: [Kind; 7] = [
    Kind {
        name: "a reference",
        made: "let u = [1]; let w = [2]; let x = &w[0]",
        changes: CHANGES,
        read: "print(x)",
        binds: &["x = &u[0]", "x = &u[0]", "x = &w[0]"],
        end: "print(x)",
    },
    Kind {
        name: "a reference in a field",
        made: "let u = [1]; let w = [2]; let x = H { r: &w[0], n: 1 }",
        changes: CHANGES,
        read: "print(x.r)",
        binds: &["x.r = &u[0]", "x.r = &u[0]", "x.r = &w[0]"],
        end: "print(x.r)",
    },
    Kind {
        name: "a reference in a tuple",
        made: "let u = [1]; let w = [2]; let x = (&w[0], 1)",
        changes: CHANGES,
        read: "print(x.0)",
        binds: &["x.0 = &u[0]", "x.0 = &u[0]", "x.0 = &w[0]"],
        end: "print(x.0)",
    },
    Kind {
        name: "a reference in an option",
        made: "let u = [1]; let w = [2]; let x = H { r: Some(&w[0]), n: 1 }",
        changes: CHANGES,
        read: "match x.r { Some(q) => print(q), None => () }",
        binds: &["x.r = Some(&u[0])", "x.r = Some(&u[0])", "x.r = None"],
        end: "match x.r { Some(q) => print(q), None => () }",
    },
    Kind {
        name: "a list",
        made: "let x = [1]",
        changes: &["take(x)", "take(x); x = [3]"],
        read: "print(x.len())",
        binds: &["x = [3]"],
        end: "print(x.len())",
    },
    Kind {
        name: "a linear value",
        made: "let x = Tx(1)",
        changes: &["commit(x); hf(); x = Tx(2)", "commit(x); x = Tx(2)"],
        read: "print(x.id)",
        binds: &["print(x.id)"],
        end: "commit(x)",
    },
    Kind {
        name: "a linear option",
        made: "let x = Some(Tx(1))",
        changes: &[
            "match x { Some(q) => commit(q), None => () }; x = None",
            "match x { Some(q) => commit(q), None => () }; hf(); x = Some(Tx(3))",
        ],
        read: "print(1)",
        binds: &["print(2)"],
        end: "match x { Some(q) => commit(q), None => () }",
    },
];

/// Makes the parts of one program.
struct Writer<'a> {
    /// The source of random numbers.
    rng: &'a mut Rng,
    /// The value of the site.
    kind: &'static Kind,
}

impl Writer<'_> {
    /// One to three statements at depth `depth`.
    fn block(&mut self, depth: usize) -> String {
        let count = self.rng.pick(&[1, 2, 2, 3]);
        let parts: Vec<String> = (0..count).map(|_| self.stmt(depth)).collect();
        parts.join("; ")
    }

    /// One statement.
    fn stmt(&mut self, depth: usize) -> String {
        let next = depth + 1;
        match self.rng.below(if depth > 2 { 12 } else { 20 }) {
            0..=2 => self.rng.pick(self.kind.binds).to_string(),
            3 | 4 => self.rng.pick(self.kind.changes).to_string(),
            5 => self.kind.read.to_string(),
            6 | 7 => self
                .rng
                .pick(&[
                    "if random() % 2 == 0 { fail(\"x\") }",
                    "fail(\"y\")",
                    "hf()",
                ])
                .to_string(),
            8..=10 => self
                .rng
                .pick(&["ha()", "hb()", "hab()", "print(a(2))", "print(b(2))"])
                .to_string(),
            11 => "print(0)".to_string(),
            12..=14 => self.handle(next),
            15 | 16 => self.scope(next),
            17 => format!("if random() % 2 == 0 {{ {}; () }}", self.block(next)),
            18 => format!("for i in 0..2 {{ {}; () }}", self.block(next)),
            _ => format!("call(|| {{ {}; () }})", self.block(next)),
        }
    }

    /// A `scope`.
    fn scope(&mut self, depth: usize) -> String {
        let code = self.block(depth);
        match self.rng.below(3) {
            0 => format!("scope {{ s => {code}; let t = s.spawn(|| print(1)); t.join(); () }}"),
            1 => format!("scope {{ s => let t = s.spawn(|| hf()); {code}; t.join(); () }}"),
            _ => format!("scope {{ s => {code}; () }}"),
        }
    }

    /// A `handle` of a random effect.
    fn handle(&mut self, depth: usize) -> String {
        let code = self.block(depth);
        if self.rng.chance(40) {
            let act = if self.rng.chance(50) {
                self.block(depth)
            } else {
                "print(3)".to_string()
            };
            return format!("handle Fail {{ fn fail(m) {{ {act}; () }} }} in {{ {code}; () }}");
        }
        let head = self.rng.pick(&["A { fn a(k)", "B { fn b(k)"]);
        let act = self.block(depth);
        let clause = match self.rng.below(5) {
            0 => format!("{act}; ()"),
            1 => format!("resume(1); {act}; ()"),
            2 => format!("{act}; resume(1); {}; ()", self.block(depth)),
            _ => format!("{act}; resume(1)"),
        };
        format!("handle {head} {{ {clause} }} }} in {{ {code}; () }}")
    }
}

/// The program of `seed` and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let kind = KINDS.get(rng.below(KINDS.len())).unwrap();
    let mut writer = Writer {
        rng: &mut rng,
        kind,
    };
    let code = writer.handle(0);
    let more = if writer.rng.chance(30) {
        writer.stmt(1)
    } else {
        "print(5)".to_string()
    };
    let code = if writer.rng.chance(60) {
        format!("handle Fail {{ fn fail(m) {{ () }} }} in {{ {code}; {more}; () }}")
    } else {
        format!("{code}\n  {more}")
    };
    let text = format!(
        "{HEAD}fn go() {{\n  {}\n  {code}\n  {}\n}}\n\
         fn main() {{ handle Fail {{ fn fail(m) {{ print(m) }} }} in {{ \
         handle A {{ fn a(k) {{ resume(4) }} }} in {{ \
         handle B {{ fn b(k) {{ resume(4) }} }} in {{ go() }} }} }} }}\n",
        kind.made, kind.end
    );
    (text, kind.name.to_string())
}

#[test]
fn a_change_before_a_failure_is_an_error() {
    let results = outcomes("FAILURE_PATHS", 5000, program);
    assert_faults("FAILURE_PATHS", &results);
    // The checker accepts a part of the programs of each kind.
    for k in &KINDS {
        let of_kind = || results.iter().filter(|x| x.0.kind == k.name);
        let accepted = of_kind().filter(|x| !x.1.rejected).count();
        assert!(accepted * 10 > of_kind().count(), "{}: {accepted}", k.name);
    }
}

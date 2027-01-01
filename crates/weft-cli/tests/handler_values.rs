//! A generated differential test of the checker for handlers in handlers.
//!
//! `clause_values.rs` lists the shapes of one handler and its callee. Here
//! each case is a random tree of statements: a `handle` can be in a handled
//! body, in a clause, in a closure or in a loop, and a clause can perform the
//! operations of the handlers around it. So a clause can run at a node of a
//! clause that is nested deeper than its own `handle`, or not run at all.
//!
//! The statements work on a fixed set of variables of the function: two
//! `Vec`s, a reference into one of them, a linear value, an `Option` of a
//! linear value and a closure that owns a linear value. Some statements hold
//! a reference, a linear value, a closure or a task while the next statement
//! runs, also while that statement is the `resume` of a clause.
//!
//! The run and the report are those of `carrier_values.rs`
//! (`differential/seeded.rs`): each program where the oracle finds a fault
//! must have a checker error, and the fact oracle accepts each program that
//! the checker accepts. `HANDLER_VALUES_FROM` and `HANDLER_VALUES_COUNT`
//! select other seeds, `HANDLER_VALUES_FP=1` prints each false positive, and
//! `HANDLER_VALUES_GAP=1` prints each body of the proof gap.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{self, Case, Outcome, Rng};
use std::sync::OnceLock;

/// The number of programs.
const COUNT: u64 = 8_000;

const HEAD: &str = r"linear struct Tx { id: u64 }
    on abort = rollback
fn rollback(t: Tx) { let Tx(i) = t }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn show(x: &u64) { print(x) }
fn give(v: Vec<u64>) { }
fn eat(o: Option<Tx>) { match o { Some(x) => rollback(x), None => () } }
fn apply(f: fn()) { f() }
effect A { fn a() }
effect B { fn b() }
effect C { fn cc() }
effect M { multi fn m() -> bool }
effect P { fn pp(x: &u64) }
effect Q { fn qq() -> &u64 }
effect L { fn ll(x: Tx) }
fn a2() / A { a() }
fn ab() / A, B { a(); b() }
fn qa() / A { handle B { fn b() { a(); resume(()) } } in { b() } }
fn qb() / B { handle A { fn a() { resume(()); b() } } in { a() } }
fn stopa() / A { handle B { fn b() { a() } } in { b(); a() } }
fn ifa(c: bool) / A, B { if c { a() } else { b() } }
fn runa(f: fn()) { handle A { fn a() { resume(()) } } in { f() } }
fn runb(f: fn()) / A { handle B { fn b() { a(); resume(()) } } in { f() } }
";

/// The operation of a handler.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Op {
    A,
    B,
    C,
    /// A `multi` operation.
    Multi,
    /// An operation with a reference as its argument.
    Ref,
    /// An operation that gives a reference.
    Get,
    /// An operation with a linear value as its argument.
    Linear,
    Fail,
}

/// The operations, the frequent ones more than once.
const OPS: [Op; 11] = [
    Op::A,
    Op::A,
    Op::A,
    Op::B,
    Op::B,
    Op::C,
    Op::Multi,
    Op::Ref,
    Op::Get,
    Op::Linear,
    Op::Fail,
];

impl Op {
    /// The effect and the head of the clause.
    const fn clause(self) -> (&'static str, &'static str) {
        match self {
            Self::A => ("A", "a()"),
            Self::B => ("B", "b()"),
            Self::C => ("C", "cc()"),
            Self::Multi => ("M", "m()"),
            Self::Ref => ("P", "pp(x)"),
            Self::Get => ("Q", "qq()"),
            Self::Linear => ("L", "ll(x)"),
            Self::Fail => ("Fail", "fail(msg)"),
        }
    }

    /// The values that a clause can give to `resume`.
    const fn values(self) -> &'static [&'static str] {
        match self {
            Self::Multi => &["true", "false"],
            Self::Get => &["&v[0]", "&w[0]", "r"],
            Self::Fail => &[],
            _ => &["()"],
        }
    }

    /// What a clause can do with its parameter.
    const fn param_uses(self) -> &'static [&'static str] {
        match self {
            Self::Ref => &["show(x)", "show(x)", "r = x"],
            Self::Linear => &["rollback(x)", "o = Some(x)", "t = x"],
            _ => &[],
        }
    }

    /// The statements that perform the operation.
    const fn performs(self) -> &'static [&'static str] {
        match self {
            Self::A => &["a()", "a()", "a2()", "stopa()"],
            Self::B => &["b()", "b()"],
            Self::C => &["cc()"],
            Self::Multi => &["if m() { {} } else { {} }", "let z = m()"],
            Self::Ref => &["pp(&v[0])", "pp(r)"],
            Self::Get => &["show(qq())", "r = qq()"],
            Self::Linear => &["ll(begin(7))", "ll(t)"],
            Self::Fail => &[r#"fail("x")"#],
        }
    }
}

/// The statements that work on the variables, by variable.
const ACTIONS: [&[&str]; 8] = [
    &["v.clear()", "v.push(5)", "give(v)", "v = [4]", "w.clear()"],
    &["v.clear()", "v.push(5)", "give(v)", "v = [4]", "w.clear()"],
    &["show(r)", "show(r)", "r = &v[0]", "r = &w[0]"],
    &["show(r)", "show(r)", "r = &v[0]", "r = &w[0]"],
    &[
        "rollback(t)",
        "t = begin(3)",
        "rollback(t); t = begin(4)",
        "g()",
    ],
    &["rollback(t)", "rollback(t)", "g()"],
    &[
        "eat(o)",
        "eat(o); o = None",
        "o = Some(begin(5))",
        "eat(o); o = Some(begin(6))",
    ],
    &[],
];

/// The place of a statement.
#[derive(Clone, Default)]
struct Place {
    /// The `resume` that the clause around the statement still has to make.
    resume: Option<String>,
    /// What the clauses around the statement can do with their parameters.
    params: Vec<&'static str>,
    /// The operations of the handlers around the statement.
    on: Vec<Op>,
}

/// A program while the generator writes it.
struct Gen {
    rng: Rng,
    names: usize,
}

impl Gen {
    /// A new name that begins with `prefix`.
    fn name(&mut self, prefix: &str) -> String {
        self.names += 1;
        format!("{prefix}{}", self.names)
    }

    /// A statement that works on the variables.
    fn action(&mut self, at: &Place) -> String {
        let all = self.rng.pick(&ACTIONS);
        let one = if !all.is_empty() {
            self.rng.pick(all)
        } else if at.params.is_empty() {
            "print(v[0])"
        } else {
            self.rng.pick(&at.params)
        };
        one.to_string()
    }

    /// A statement that performs one of the operations at `at`.
    fn perform(&mut self, at: &Place) -> String {
        let mut all: Vec<&str> = at.on.iter().flat_map(|o| o.performs()).copied().collect();
        if at.on.contains(&Op::A) {
            all.push("qa()");
            all.extend(if at.on.contains(&Op::B) {
                &["ab()", "qb()", "ifa(c)", "ifa(d)", "runb(|| b())"][..]
            } else {
                &["runa(|| a())"][..]
            });
        }
        if all.is_empty() {
            return self.action(at);
        }
        let mut s = self.rng.pick(&all).to_string();
        while s.contains("{}") {
            s = s.replacen("{}", &self.action(at), 1);
        }
        s
    }

    /// A statement with at most `depth` levels of statements in it. A
    /// statement in a clause can be the `resume` of the clause.
    fn stmt(&mut self, depth: usize, at: &mut Place) -> String {
        if at.resume.is_some() && self.rng.chance(45) {
            let again = self.rng.chance(7);
            let r = at.resume.clone().unwrap();
            if !again {
                at.resume = None;
            }
            return r;
        }
        if depth == 0 || self.rng.chance(35) {
            return if self.rng.chance(60) {
                self.perform(at)
            } else {
                self.action(at)
            };
        }
        let d = depth - 1;
        match self.rng.below(10) {
            0..=2 => self.handle(d, at),
            3 => {
                let q = self.name("q");
                format!("let {q} = &v[0]; {}; show({q})", self.stmt(d, at))
            }
            4 => {
                let u = self.name("u");
                format!("let {u} = begin(2); {}; rollback({u})", self.stmt(d, at))
            }
            5 => {
                let c = self.rng.pick(&["c", "d"]);
                let then = self.stmt(d, at);
                let other = if self.rng.chance(60) {
                    self.action(at)
                } else {
                    "()".to_string()
                };
                format!("if {c} {{ {then} }} else {{ {other} }}")
            }
            6 => format!("{}; {}", self.stmt(d, at), self.stmt(d, at)),
            7 => {
                let i = self.name("i");
                let body = self.apart(d, at);
                format!("let {i} = 0; while {i} < 2 {{ {i} = {i} + 1; {body} }}")
            }
            8 => {
                let f = self.name("f");
                let body = self.apart(d, at);
                let next = self.stmt(d, at);
                let run = self.rng.pick(&[format!("{f}()"), format!("apply({f})")]);
                format!("let {f} = || {{ {body} }}; {next}; {run}")
            }
            _ => {
                let body = self.apart(d, at);
                let next = self.stmt(0, at);
                format!("scope {{ s => s.spawn(|| {{ {body} }}); {next} }}")
            }
        }
    }

    /// A statement that cannot make the `resume` of the clause around it.
    fn apart(&mut self, depth: usize, at: &Place) -> String {
        let mut inner = Place {
            resume: None,
            ..at.clone()
        };
        self.stmt(depth, &mut inner)
    }

    /// One or two handlers around a body.
    fn handle(&mut self, depth: usize, at: &Place) -> String {
        let mut ops: Vec<Op> = Vec::new();
        for _ in 0..self.rng.pick(&[1, 1, 1, 2, 2]) {
            let op = self.rng.pick(&OPS);
            if !ops.contains(&op) {
                ops.push(op);
            }
        }
        let clauses: Vec<String> = ops.iter().map(|&o| self.clause(o, depth, at)).collect();
        let mut inner = Place {
            resume: None,
            ..at.clone()
        };
        inner.on.extend(&ops);
        let body: Vec<String> = (0..self.rng.pick(&[1, 2, 2]))
            .map(|_| self.stmt(depth, &mut inner))
            .collect();
        clauses.iter().fold(body.join("; "), |body, c| {
            format!("handle {c} in {{ {body}; () }}")
        })
    }

    /// A handler of the operation `op`: one clause.
    fn clause(&mut self, op: Op, depth: usize, at: &Place) -> String {
        let mut inner = Place {
            resume: None,
            params: [op.param_uses(), op.param_uses()].concat(),
            on: at.on.clone(),
        };
        if self.rng.chance(50) {
            inner.params.extend(&at.params);
        }
        if !op.values().is_empty() && self.rng.chance(85) {
            inner.resume = Some(format!("resume({})", self.rng.pick(op.values())));
        }
        let mut body = Vec::new();
        if op == Op::Linear && self.rng.chance(70) {
            body.push("rollback(x)".to_string());
            inner.params.clear();
        }
        for _ in 0..self.rng.pick(&[0, 1, 1, 2]) {
            body.push(self.stmt(depth.min(1), &mut inner));
        }
        if let Some(r) = inner.resume.take() {
            body.push(r);
            if op == Op::Multi && self.rng.chance(50) {
                body.push("resume(false)".to_string());
            }
            if self.rng.chance(35) {
                body.push(self.action(&inner));
            }
        }
        body.push("()".to_string());
        let (effect, head) = op.clause();
        format!("{effect} {{ fn {head} {{ {} }} }}", body.join("; "))
    }
}

/// The program of the seed `seed`, with its kind.
fn program(seed: u64) -> (String, String) {
    let mut g = Gen {
        rng: Rng(seed),
        names: 0,
    };
    let depth = g.rng.pick(&[3, 3, 5]);
    let site = Place::default();
    let mut body = Vec::new();
    if g.rng.chance(30) {
        body.push(g.action(&site));
    }
    body.push(g.handle(depth, &site));
    if g.rng.chance(40) {
        body.push(g.action(&site));
    }
    let body = body.join("; ");
    let has = |all: &[&str]| all.iter().any(|x| body.contains(x));
    let mut before = vec!["let v: Vec<u64> = [1, 2]", "let w: Vec<u64> = [3]"];
    let mut after = Vec::new();
    if has(&["(r)", "r = "]) {
        before.push(g.rng.pick(&["let r = &w[0]", "let r = &v[0]"]));
        if g.rng.chance(50) {
            after.push("show(r)");
        }
    }
    if has(&["(t)", "t = "]) {
        before.push("let t = begin(1)");
        if g.rng.chance(60) {
            after.push("rollback(t)");
        }
    }
    if has(&["g()"]) {
        before.extend(["let y = begin(8)", "let g = || rollback(y)"]);
        if g.rng.chance(40) {
            after.push("g()");
        }
    }
    if has(&["(o)", "o = "]) {
        before.push(
            g.rng
                .pick(&["let o = Some(begin(1))", "let o: Option<Tx> = None"]),
        );
        if g.rng.chance(75) {
            after.push("eat(o)");
        }
    }
    let lines = [before, vec![body.as_str()], after].concat();
    let src = format!(
        "{HEAD}\nfn case(c: bool, d: bool) {{\n    {}\n}}\nfn main() {{\n    \
         case(true, true); case(true, false); case(false, true); case(false, false)\n}}\n",
        lines.join("\n    ").replace("; ", "\n    ")
    );
    (src, format!("depth {depth}"))
}

/// The cases and their outcomes, computed one time for the tests.
fn outcomes() -> &'static [(Case, Outcome)] {
    static ALL: OnceLock<Vec<(Case, Outcome)>> = OnceLock::new();
    ALL.get_or_init(|| seeded::outcomes("HANDLER_VALUES", COUNT, program))
}

#[test]
fn each_fault_of_a_nested_handler_is_an_error() {
    seeded::assert_sound("HANDLER_VALUES", outcomes());
}

/// The most bodies of the cases that have no proof while the checker accepts
/// their function (the soundness gap of track P), at the last count. When a
/// change closes a part of the gap, decrease the count.
/// More mirror glue (the bindings that a run of another body
/// gives, merged captures, joins of kept values and task results, and a
/// refinement check in each retry) closes 5 more: 84. A rebinding of a
/// captured reference in a run of another body (`read_after_or_at`) and the
/// versions that the exit of a handle binds close 8 more: 76.
/// The merge of the track P branches (wide closure values, results
/// through an `Rc` handle at each depth, new values of captured references)
/// closes 2 more: 74.
/// A closure that gives a captured reference to an operation gives the clause
/// only the place of the reference (`Given::exact`, corpus program 376): this
/// removes the false W0301 of seed 4142. Its function now passes the
/// checker, and its body `case` has no effects proof (the effects mirror does
/// not hold the state of the facts of the checker): 77. The merge with main
/// (the count of 74 above) gives 75.
/// Three programs pass the checker now (seeds 1179 and 4393: a clause that
/// gives a closure to a callee, corpus program 459; seed 3639 had a false
/// W0502), and their body `case` has no effects proof for the reason above: 78.
/// The copies of the frames and the versions of a part in more shapes
/// (program 444) close 3 more: 75.
/// The changes that a stopped clause leaves on the path of its abort (hole
/// hunt round 54, program 492) are changes of a place of a caller in the
/// closure `f1` of seed 259. A clause of its maker gives that closure a
/// reference, so the checker does not support the program (W0708, stage F16).
/// The program had errors before too (W0301, W0302). All its 15 bodies count: 90.
/// Round 82 of the hole hunt removes a refusal of calls (`GIVES_BACK`): 45.
const GAP_BODIES: usize = 45;

/// The proof coverage of the cases: the count of the bodies in the gap must
/// not grow.
#[test]
fn the_proof_gap_of_the_nested_handlers_does_not_grow() {
    let gap = seeded::gap("HANDLER_VALUES", outcomes());
    assert_eq!(
        gap, GAP_BODIES,
        "the soundness gap of the nested handlers changes: {gap}, at most {GAP_BODIES}"
    );
}

//! A generated differential test of the checker for the order of the code of
//! one handler.
//!
//! `handler_values.rs` makes deep trees of handlers. Here each case has one
//! handler with three clauses, and a clause can store a value that other code
//! uses later: a closure, a reference or a linear value. The later code is
//! the code after a `resume` of another run, the clause of the next operation
//! of the same call, or a closure or a function that performs the operation
//! and then runs a function value. A clause can also end the `handle` while
//! other clauses wait at their `resume`.
//!
//! The run and the report are those of `carrier_values.rs`
//! (`differential/seeded.rs`): each program where the oracle finds a fault
//! must have a checker error, and the fact oracle accepts each program that
//! the checker accepts. `STORED_VALUES_FROM` and `STORED_VALUES_COUNT` select
//! other seeds, `STORED_VALUES_FP=1` prints each false positive, and
//! `STORED_VALUES_GAP=1` prints each body of the proof gap.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{self, Case, Outcome, Rng};
use std::sync::OnceLock;

/// The number of programs.
const COUNT: u64 = 12_000;

const HEAD: &str = r"linear struct Tx { id: u64 }
    on abort = rollback
struct J { f: fn() }
fn rollback(t: Tx) { let Tx(i) = t }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn eat(o: Option<Tx>) { match o { Some(x) => rollback(x), None => () } }
fn show(x: &u64) { print(x) }
fn give(v: Vec<u64>) { }
fn noop() { }
fn apply(f: fn()) { f() }
effect T { fn ta(), fn tb(), fn tc() }
effect B { fn b() }
fn one() / T { ta() }
fn both() / T { ta(); tb() }
fn either(c: bool) / T { if c { tb() } else { tc() } }
fn then(h: fn()) / T { ta(); h() }
fn around(h: fn()) / T { h(); tb(); h() }
";

/// The statements that work on one kind of variable.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Owner,
    Ref,
    Closure,
    Linear,
    Plain,
}

impl Kind {
    /// The statements.
    const fn actions(self) -> &'static [&'static str] {
        match self {
            Self::Owner => &["v.clear()", "v.push(5)", "give(v)", "v = [4]"],
            Self::Ref => &["show(r)", "show(r)", "r = &v[0]", "r = &w[0]"],
            Self::Closure => &[
                "g()",
                "g()",
                "apply(g)",
                "g = || v.clear()",
                "g = || v.push(1)",
                "g = || show(r)",
                "g = noop",
                "j.f = || v.clear()",
                "apply(j.f)",
                "g = j.f",
            ],
            Self::Linear => &[
                "rollback(t)",
                "t = begin(3)",
                "g = || rollback(t)",
                "g = || rollback(t)",
                "g()",
                "g()",
                "if d { g = || rollback(t) } else { g = || v.clear() }",
                "eat(o)",
                "o = Some(t)",
                "o = Some(begin(4))",
            ],
            Self::Plain => &["w.clear()", "print(v[0])"],
        }
    }
}

/// A program while the generator writes it.
struct Gen {
    rng: Rng,
    names: usize,
    /// The kinds of the statements of this program.
    kinds: &'static [Kind],
    /// The `handle` gives a reference.
    gives_ref: bool,
}

impl Gen {
    /// A new name that begins with `prefix`.
    fn name(&mut self, prefix: &str) -> String {
        self.names += 1;
        format!("{prefix}{}", self.names)
    }

    /// A statement that works on a variable.
    fn action(&mut self) -> String {
        let kind = self.rng.pick(self.kinds);
        self.rng.pick(kind.actions()).to_string()
    }

    /// An action, at times in an `if`.
    fn stmt(&mut self) -> String {
        let a = self.action();
        if self.rng.chance(20) {
            let c = self.rng.pick(&["c", "d"]);
            format!("if {c} {{ {a} }}")
        } else {
            a
        }
    }

    /// Between `0` and `most` statements.
    fn stmts(&mut self, most: usize) -> Vec<String> {
        (0..self.rng.below(most + 1)).map(|_| self.stmt()).collect()
    }

    /// The value of a clause or of the handled body.
    fn value(&mut self) -> String {
        if self.gives_ref {
            self.rng.pick(&["&v[0]", "&w[0]", "r"]).to_string()
        } else {
            "()".to_string()
        }
    }

    /// The clause of operation `op`.
    fn clause(&mut self, op: &str) -> String {
        let mut body = Vec::new();
        if self.rng.chance(25) {
            body.push(self.stmt());
        }
        match self.rng.below(10) {
            0..=6 if self.gives_ref => {
                body.push("let x = resume(())".to_string());
                body.extend(self.stmts(2));
                if self.rng.chance(50) {
                    body.push("show(x)".to_string());
                }
                let other = self.value();
                body.push(self.rng.pick(&["x".to_string(), "x".to_string(), other]));
            }
            0..=6 => {
                body.push("resume(())".to_string());
                body.extend(self.stmts(2));
                body.push("()".to_string());
            }
            7 if !self.gives_ref => {
                let (a, b) = (self.stmt(), self.stmt());
                body.push(format!("if c {{ resume(()); {a}; () }} else {{ {b}; () }}"));
            }
            _ => {
                body.extend(self.stmts(1));
                body.push(self.value());
            }
        }
        format!("fn {op}() {{ {} }}", body.join("; "))
    }

    /// A statement of the handled body with at most `depth` levels in it.
    fn perform(&mut self, depth: usize) -> String {
        let k = self.rng.below(100);
        if depth == 0 || k < 45 {
            let all = [
                "ta()",
                "ta()",
                "tb()",
                "tc()",
                "one()",
                "both()",
                "either(c)",
                "either(d)",
            ];
            return self.rng.pick(&all).to_string();
        }
        let d = depth - 1;
        match k {
            45..=57 => self.stmt(),
            58..=67 => {
                let c = self.rng.pick(&["c", "d"]);
                format!("if {c} {{ {} }}", self.perform(d))
            }
            68..=75 => {
                let i = self.name("i");
                let body = self.perform(0);
                format!("let {i} = 0; while {i} < 2 {{ {i} = {i} + 1; {body} }}")
            }
            76..=85 => self.closure(),
            86..=90 => {
                let (clause, body) = (self.perform(0), self.perform(d));
                format!("handle B {{ fn b() {{ {clause}; resume(()) }} }} in {{ b(); {body}; () }}")
            }
            _ => format!("{}; {}", self.perform(d), self.perform(d)),
        }
    }

    /// A closure that performs an operation or runs code after one.
    fn closure(&mut self) -> String {
        let f = self.name("f");
        let (op, act) = (self.perform(0), self.stmt());
        match self.rng.below(6) {
            0 | 1 => format!("let {f} = || {{ {op}; {act}; () }}; {f}()"),
            2 => format!("let {f} = || {{ {act}; {op}; () }}; apply({f})"),
            3 => format!("then(|| {{ {act}; () }})"),
            4 => format!("around(|| {{ {act}; () }})"),
            _ => format!("let {f} = || {{ {act}; () }}; {op}; {f}()"),
        }
    }
}

/// The kinds of the statements of a program, with a name for the histogram.
const KINDS: [(&str, &[Kind]); 8] = {
    use Kind::{Closure, Linear, Owner, Plain, Ref};
    [
        ("closure", &[Closure]),
        ("closure", &[Closure, Ref]),
        ("closure", &[Closure, Owner, Plain]),
        ("ref", &[Owner, Ref]),
        ("ref", &[Ref, Closure, Owner, Plain]),
        ("move", &[Owner]),
        ("linear", &[Linear]),
        ("linear", &[Linear, Closure]),
    ]
};

/// The program of the seed `seed`, with its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let (kind, kinds) = rng.pick(&KINDS);
    let gives_ref = rng.chance(30);
    let mut g = Gen {
        rng,
        names: 0,
        kinds,
        gives_ref,
    };
    let clauses = ["ta", "tb", "tc"].map(|op| g.clause(op)).join("\n");
    let mut body: Vec<String> = (0..=g.rng.below(3)).map(|_| g.perform(2)).collect();
    body.push(g.value());
    let mut lines = vec![
        "let v: Vec<u64> = [1, 2]".to_string(),
        "let w: Vec<u64> = [3]".to_string(),
        g.rng.pick(&["let r = &w[0]", "let r = &v[0]"]).to_string(),
        g.rng
            .pick(&["let g = noop", "let g = noop", "let g = || v.clear()"])
            .to_string(),
        "let j = J { f: noop }".to_string(),
    ];
    let linear = kinds.contains(&Kind::Linear);
    if linear {
        lines.push("let t = begin(1)".to_string());
        lines.push("let o: Option<Tx> = None".to_string());
    }
    let result = if gives_ref { "let z = " } else { "" };
    lines.push(format!(
        "{result}handle T {{ {clauses} }} in {{ {} }}",
        body.join("; ")
    ));
    let show = gives_ref && g.rng.chance(70);
    let late = g.rng.chance(50);
    if show && !late {
        lines.push("show(z)".to_string());
    }
    lines.extend((0..g.rng.pick(&[0, 1, 1, 2])).map(|_| g.action()));
    if show && late {
        lines.push("show(z)".to_string());
    }
    if linear {
        let ends = [
            "()",
            "rollback(t)",
            "g()",
            "eat(o)",
            "eat(o); rollback(t)",
            "g(); eat(o)",
        ];
        lines.push(g.rng.pick(&ends).to_string());
    }
    let src = format!(
        "{HEAD}\nfn case(c: bool, d: bool) {{\n    {}\n}}\nfn main() {{\n    \
         case(true, true); case(true, false); case(false, true); case(false, false)\n}}\n",
        lines.join("\n    ").replace("; ", "\n    ")
    );
    (src, kind.to_string())
}

/// The cases and their outcomes, computed one time for the tests.
fn outcomes() -> &'static [(Case, Outcome)] {
    static ALL: OnceLock<Vec<(Case, Outcome)>> = OnceLock::new();
    ALL.get_or_init(|| seeded::outcomes("STORED_VALUES", COUNT, program))
}

#[test]
fn each_fault_of_a_stored_value_is_an_error() {
    seeded::assert_sound("STORED_VALUES", outcomes());
}

/// The most bodies of the cases that have no proof while the checker accepts
/// their function (the soundness gap of track P), at the last count. When a
/// change closes a part of the gap, decrease the count.
/// The function values of calls and scopes in the mirror (PR #402) close
/// 20 bodies: 1474. The closure values that a run of another body gives a
/// new value (`foreign_clo_binds`) and the aggregates of aggregates of
/// closures (`closure_temp`) close 13 more: 1461.
/// More mirror glue (the bindings that a run of another body
/// gives, merged captures, joins of kept values and task results, and a
/// refinement check in each retry) closes 49 more: 1412. The retries of
/// the last carried values (`carrier_values`) close 56 more: 1356. The
/// versions that the exit of a handle binds, the abort values on a path that
/// no clause takes, and the retries for a base mirror that fails close 35
/// more: 1321.
/// The retries of the enum payloads (unread versions, operands with no
/// place, closure values with references, wider copies, values with no
/// reference, and the check of B1rc in each retry) close 591 more: 730.
/// The merge of the track P branches (wide closure values, results
/// through an `Rc` handle at each depth, new values of captured references)
/// closes 5 more: 725.
/// The versions of enum values with other places (program 371) close
/// 12 more: 713.
/// The merge with main (rounds 5 and 6 of the hole hunt) and a binding at
/// the last end of a variable of a made closure (`foreign_ref_binds`)
/// close 11 more: 702.
/// The values that a clause or a closure stores (program 372: a function
/// item is a value with no reference, and a kill at a node that runs no
/// code is not an end) close 412 more: 301.
/// The merge of the two counts above (main with its made closures, and
/// program 372): 330.
/// The closures that put only plain function values into a field of a
/// function type (`known_fn_slot`, corpus program 375) remove 28 false
/// positives. Their functions now pass the checker, and 8 of their bodies
/// have no proof for the reasons above that were there before.
/// The merge of `known_fn_slot` with the count above adds 6: 336.
/// The bindings of the copy of the frame that holds a reference, and the
/// new starts of the copied locals before a choice at a `Copy` node
/// (`embed::frame_copy_binds`, program 377), close 33 more: 303.
/// A store of a plain closure in a place that a closure changes makes no
/// linear value (hole hunt round 16): the checker accepts 6 programs more
/// (it gave a false W0601), each with a body in the gap: 307.
/// The copies of the frames and the versions of a part in more shapes
/// (program 444) close 46 more: 261.
const GAP_BODIES: usize = 261;

/// The proof coverage of the cases: the count of the bodies in the gap must
/// not grow.
#[test]
fn the_proof_gap_of_the_stored_values_does_not_grow() {
    let gap = seeded::gap("STORED_VALUES", outcomes());
    assert_eq!(
        gap, GAP_BODIES,
        "the soundness gap of the stored values changes: {gap}, at most {GAP_BODIES}"
    );
}

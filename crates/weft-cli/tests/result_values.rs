//! A generated differential test of the checker for the results of function
//! values that a generic function gives back.
//!
//! The callee gets two or three functions that give a reference. It runs them
//! in a random order, keeps the results in locals, moves them between the
//! locals (also in closures, clauses and loops), and gives one of them back.
//! The functions of the caller point into a vector, or read and change a
//! captured reference. Then the caller changes a vector and reads the result.
//!
//! The run and the report are those of `carrier_values.rs`
//! (`differential/seeded.rs`): each program where the oracle finds a fault
//! must have a checker error, and the fact oracle accepts each program that
//! the checker accepts. `RESULT_VALUES_FROM` and `RESULT_VALUES_COUNT` select
//! other seeds, `RESULT_VALUES_FP=1` prints each false positive, and
//! `RESULT_VALUES_GAP=1` prints each body of the proof gap.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{self, Case, Outcome, Rng};
use std::sync::OnceLock;

/// The number of programs.
const COUNT: u64 = 6_000;

const HEAD: &str = r"struct P { n: u64 }
effect E { fn op() }
fn p(n: u64) -> P { P { n: n } }
fn id<T>(x: T) -> T { x }
fn call0<T>(f: fn() -> T) -> T { f() }
fn first<T>(a: T, b: T) -> T { a }
fn see(q: &P) { print(q.n) }
";

/// The type of a result.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Ty {
    /// The type parameter `T`.
    Param,
    /// The type `&P`.
    Ref,
}

impl Ty {
    const fn text(self) -> &'static str {
        match self {
            Self::Param => "T",
            Self::Ref => "&P",
        }
    }
}

/// A generated callee: its functions with their result types, and its locals.
#[derive(Default)]
struct Callee {
    fns: Vec<(&'static str, Ty)>,
    locals: Vec<(String, Ty)>,
}

struct Gen {
    r: Rng,
    names: u32,
}

impl Gen {
    fn name(&mut self, p: &str) -> String {
        self.names += 1;
        format!("{p}{}", self.names)
    }

    /// One of `xs`, if there is one.
    fn one_of<X: Clone>(&mut self, xs: &[X]) -> Option<X> {
        if xs.is_empty() {
            return None;
        }
        let i = self.r.below(xs.len());
        xs.get(i).cloned()
    }

    /// The type of one of the functions of `c`.
    fn some_ty(&mut self, c: &Callee) -> Ty {
        self.one_of(&c.fns).map_or(Ty::Param, |(_, t)| t)
    }

    /// An expression of type `t`. The callee has a function of this type.
    fn expr(&mut self, c: &Callee, t: Ty, depth: usize) -> String {
        let fns: Vec<&str> = c.fns.iter().filter(|x| x.1 == t).map(|x| x.0).collect();
        let locals: Vec<&String> = c.locals.iter().filter(|x| x.1 == t).map(|x| &x.0).collect();
        let f = self.one_of(&fns).unwrap_or("f");
        let e = match self.one_of(&locals) {
            Some(x) if self.r.chance(50) => x.clone(),
            _ => format!("{f}()"),
        };
        if depth == 0 {
            return e;
        }
        match self.r.below(100) {
            0..=7 => format!("id({e})"),
            8..=13 => format!("call0({f})"),
            14..=21 => {
                let (a, b) = (self.expr(c, t, depth - 1), self.expr(c, t, depth - 1));
                format!("if k {{ {a} }} else {{ {b} }}")
            }
            22..=27 => {
                let (a, b) = (self.expr(c, t, depth - 1), self.expr(c, t, depth - 1));
                format!("first({a}, {b})")
            }
            28..=32 => format!("{{ let i = {e}; i }}"),
            _ => e,
        }
    }

    /// A statement. At the top of the callee it can bind a new local.
    fn stmt(&mut self, c: &mut Callee, top: bool, depth: usize) -> String {
        let t = self.some_ty(c);
        let local = self.one_of(&c.locals);
        let refs: Vec<String> = c
            .locals
            .iter()
            .filter(|x| x.1 == Ty::Ref)
            .map(|x| x.0.clone())
            .collect();
        match (self.r.below(100), local, depth) {
            (40..=59, Some((x, t)), _) => format!("{x} = {}", self.expr(c, t, 2)),
            (60..=69, _, _) if !refs.is_empty() => {
                let x = self.one_of(&refs).unwrap_or_default();
                if self.r.chance(60) {
                    format!("print({x}.n)")
                } else {
                    format!("see({x})")
                }
            }
            (70..=77, _, 1..) => format!("if k {{ {}; () }}", self.stmt(c, false, depth - 1)),
            (78..=83, _, 1..) => {
                let s = self.stmt(c, false, depth - 1);
                format!("for i in 0..2 {{ {s}; () }}")
            }
            (84..=91, Some((x, t)), _) => {
                let (e, g) = (self.expr(c, t, 2), self.name("c"));
                format!("let {g} = || {{ {x} = {e}; () }}; {g}()")
            }
            (92..=95, _, 1..) => {
                let clause = self.stmt(c, false, depth - 1);
                let body = self.stmt(c, false, depth - 1);
                format!(
                    "handle E {{ fn op() {{ {clause}; resume(()) }} }} in {{ {body}; op(); () }}"
                )
            }
            (96.., _, _) => format!("{}()", self.one_of(&c.fns).map_or("f", |x| x.0)),
            _ => {
                let (e, x) = (self.expr(c, t, 2), self.name("x"));
                if top {
                    c.locals.push((x.clone(), t));
                }
                format!("let {x} = {e}")
            }
        }
    }

    /// The callee `name`. It can call `before`.
    fn callee(&mut self, name: &str, before: Option<&Callee>) -> (Callee, String) {
        let n = 2 + self.r.below(2);
        let mut c = Callee::default();
        for f in ["f", "g", "h"].iter().take(n) {
            c.fns.push((f, Ty::Param));
        }
        if self.r.chance(40) {
            let i = self.r.below(n);
            c.fns[i].1 = Ty::Ref;
        }
        let mut body = Vec::new();
        for _ in 0..=self.r.below(4) {
            let s = self.stmt(&mut c, true, 2);
            body.push(s);
        }
        if let Some(b) = before.filter(|_| self.r.chance(50)) {
            let mut args = Vec::new();
            for (_, t) in &b.fns {
                let fit: Vec<&str> = c.fns.iter().filter(|x| x.1 == *t).map(|x| x.0).collect();
                args.extend(self.one_of(&fit));
            }
            if args.len() == b.fns.len() {
                body.push(format!("let y = c0(k, {})", args.join(", ")));
                c.locals.push(("y".to_string(), Ty::Param));
            }
        }
        body.push(self.expr(&c, Ty::Param, 2));
        let params: Vec<String> = c
            .fns
            .iter()
            .map(|(f, t)| format!("{f}: fn() -> {}", t.text()))
            .collect();
        let text = format!(
            "fn {name}<T>(k: bool, {}) -> T {{ {} }}\n",
            params.join(", "),
            body.join("; ")
        );
        (c, text)
    }

    fn vec(&mut self) -> &'static str {
        self.r.pick(&["v", "u", "z"])
    }

    /// A function of the caller. With `captured`, it can read or change `s`.
    fn value(&mut self, captured: bool) -> String {
        let x = self.vec();
        if captured && self.r.chance(50) {
            if self.r.chance(50) {
                return "|| s".to_string();
            }
            return format!("|| {{ s = &{x}[0]; &{}[0] }}", self.vec());
        }
        format!("|| &{x}[0]")
    }
}

/// The program of seed `seed`, and its kind: the parameters of the callee.
fn program(seed: u64) -> (String, String) {
    let mut g = Gen {
        r: Rng(seed),
        names: 0,
    };
    let (mut c, mut text) = g.callee("c0", None);
    let mut name = "c0";
    if g.r.chance(50) {
        let (d, more) = g.callee("c1", Some(&c));
        text += &more;
        (c, name) = (d, "c1");
    }
    let captured = g.r.chance(35);
    let mut body: Vec<String> = ["v", "u", "z"]
        .iter()
        .map(|x| format!("let {x}: Vec<P> = [p(1)]"))
        .collect();
    if captured {
        body.push("let s = &u[0]".to_string());
    }
    let args: Vec<String> = c.fns.iter().map(|_| g.value(captured)).collect();
    let k = g.r.chance(50);
    body.push(format!("let r = {name}({k}, {})", args.join(", ")));
    if g.r.chance(80) {
        body.push(format!("{}.push(p(2))", g.vec()));
    }
    body.push("print(r.n)".to_string());
    if captured && g.r.chance(50) {
        body.push("print(s.n)".to_string());
    }
    let kind = format!(
        "{} functions{}{}",
        c.fns.len(),
        if c.fns.iter().any(|x| x.1 == Ty::Ref) {
            ", one gives &P"
        } else {
            ""
        },
        if captured { ", captured" } else { "" }
    );
    let src = format!(
        "{HEAD}{text}fn main() / async, clock {{ {}\n}}\n",
        body.join("; ")
    );
    (src.replace("; ", "\n    "), kind)
}

/// The cases and their outcomes, computed one time for the tests.
fn outcomes() -> &'static [(Case, Outcome)] {
    static ALL: OnceLock<Vec<(Case, Outcome)>> = OnceLock::new();
    ALL.get_or_init(|| seeded::outcomes("RESULT_VALUES", COUNT, program))
}

#[test]
fn each_fault_of_a_result_that_a_callee_gives_back_is_an_error() {
    seeded::assert_sound("RESULT_VALUES", outcomes());
}

/// The most bodies of the cases that have no proof while the checker accepts
/// their function (the soundness gap of track P), at the last count. When a
/// change closes a part of the gap, decrease the count.
/// The function values of calls and scopes in the mirror (PR #402) close
/// 99 bodies: 586.
/// More mirror glue (the bindings that a run of another body
/// gives, merged captures, joins of kept values and task results, and a
/// refinement check in each retry) closes 136 more: 450. The tokens of the
/// values that a callee gives a new value (`renews_at`) close 4 more: 446.
/// The retries of the enum payloads (unread versions, operands with no
/// place, closure values with references, wider copies, values with no
/// reference, and the check of B1rc in each retry) close 204 more: 242.
/// The merge of the track P branches (wide closure values, results
/// through an `Rc` handle at each depth, new values of captured references)
/// closes 190 more: 52.
const GAP_BODIES: usize = 52;

/// The proof coverage of the cases: the count of the bodies in the gap must
/// not grow.
#[test]
fn the_proof_gap_of_the_results_that_a_callee_gives_back_does_not_grow() {
    let gap = seeded::gap("RESULT_VALUES", outcomes());
    assert_eq!(
        gap, GAP_BODIES,
        "the soundness gap of the results changes: {gap}, at most {GAP_BODIES}"
    );
}

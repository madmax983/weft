//! A generated differential test of the checker for closures that get function
//! values.
//!
//! A function of the program gives a function value `g` to a closure of the
//! caller. The closure runs `g` as plain code, in the clause of a local
//! handler, in another closure or through a callee, while a reference into a
//! captured vector is live. The caller gives a `g` that changes the same
//! vector or another one, so only the caller knows both (W0312).
//!
//! Each program where the oracle finds a fault must have a checker error
//! (`differential/seeded.rs`). The fact oracle does not check these programs:
//! the facts of the closure do not have the places of `g` (the caller of the
//! function checks them), and the fact oracle looks for them there.
//! `PARAM_CLOSURE_VALUES_FROM` and `PARAM_CLOSURE_VALUES_COUNT` select other
//! seeds, `PARAM_CLOSURE_VALUES_FP=1` prints each false positive, and
//! `PARAM_CLOSURE_VALUES_GAP=1` prints each body of the proof gap.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{self, Case, Outcome, Rng};
use std::sync::OnceLock;

/// The number of programs.
const COUNT: u64 = 4_000;

const HEAD: &str = r"struct P { n: u64 }
struct K { g: fn() }
struct KR { g: fn() -> &P }
struct Q { a: Vec<P>, b: Vec<P> }
effect E { fn op() }
effect F { fn oq() }
effect R { fn get0() -> &P }
effect G { fn hand() -> fn() }
fn p(n: u64) -> P { P { n: n } }
fn go(g: fn()) { g() }
fn get<T>(f: fn() -> T) -> T { f() }
fn plain(h: fn(fn()), g: fn()) { h(g) }
fn wrapped(h: fn(fn()), g: fn()) { h(|| g()) }
fn field(h: fn(K), g: fn()) { h(K { g: g }) }
fn listed(h: fn(Vec<fn()>), g: fn()) { h([g]) }
fn deeper(h: fn(fn()), g: fn()) { wrapped(h, g) }
fn twice(h: fn(fn()), g: fn()) { h(g); h(g) }
fn in_clause(h: fn(fn()), g: fn()) { handle E { fn op() { h(g); resume(()) } } in { op() } }
fn ref_plain(h: fn(fn() -> &P), g: fn() -> &P) { h(g) }
fn ref_wrapped(h: fn(fn() -> &P), g: fn() -> &P) { h(|| g()) }
fn ref_field(h: fn(KR), g: fn() -> &P) { h(KR { g: g }) }
fn two(h: fn(fn(), fn()), g: fn(), k: fn()) { h(g, k) }
fn two_swapped(h: fn(fn(), fn()), g: fn(), k: fn()) { h(k, g) }
";

/// The functions that give a function with no result to a closure, and how
/// the closure reads it from its parameter `y`.
const GIVERS: [(&str, &str); 7] = [
    ("plain", "y"),
    ("wrapped", "y"),
    ("field", "y.g"),
    ("listed", "y[0]"),
    ("deeper", "y"),
    ("twice", "y"),
    ("in_clause", "y"),
];

/// [`GIVERS`] for a function that gives a reference.
const REF_GIVERS: [(&str, &str); 3] = [
    ("ref_plain", "y"),
    ("ref_wrapped", "y"),
    ("ref_field", "y.g"),
];

/// The names that a statement can use.
#[derive(Clone, Default)]
struct Scope {
    /// The functions with no argument and no result.
    acts: Vec<String>,
    /// The functions that give a reference.
    refs_of: Vec<String>,
    /// The references.
    refs: Vec<String>,
}

struct Gen {
    r: Rng,
    names: u32,
}

impl Gen {
    fn name(&mut self) -> String {
        self.names += 1;
        format!("x{}", self.names)
    }

    fn list(&mut self) -> &'static str {
        self.r.pick(&["s.a", "s.b", "u"])
    }

    /// A statement that changes or reads a vector.
    fn effect(&mut self) -> String {
        let l = self.list();
        match self.r.below(5) {
            0..=2 => format!("{l}.push(p(1))"),
            3 => format!("print({l}[0].n)"),
            _ => "()".to_string(),
        }
    }

    /// A function value with no argument and no result.
    fn act(&mut self) -> String {
        let a = self.effect();
        if self.r.chance(75) {
            return format!("|| {a}");
        }
        format!("|| {{ {a}; {} }}", self.effect())
    }

    /// A function value that gives a reference.
    fn ref_of(&mut self) -> String {
        let l = self.list();
        if self.r.chance(67) {
            return format!("|| &{l}[0]");
        }
        format!("|| {{ {}.push(p(1)); &{l}[0] }}", self.list())
    }

    /// A statement that runs a function of the scope.
    fn run(&mut self, s: &Scope) -> String {
        let f = self.r.pick(&s.acts);
        match self.r.below(20) {
            0..=8 => format!("{f}()"),
            9..=11 => format!("go({f})"),
            12..=14 => format!("go(|| {{ {f}(); () }})"),
            _ => {
                let y = self.name();
                format!("let {y} = {f}; {y}()")
            }
        }
    }

    /// A statement with no block and no new name for the later ones.
    fn simple(&mut self, s: &Scope) -> String {
        let r = self.r.below(100);
        if !s.acts.is_empty() && r < 65 {
            self.run(s)
        } else if !s.refs_of.is_empty() && r < 80 {
            format!("print({}().n)", self.r.pick(&s.refs_of))
        } else if !s.refs.is_empty() && r < 90 {
            format!("print({}.n)", self.r.pick(&s.refs))
        } else {
            self.effect()
        }
    }

    /// A handler of one operation whose clause and body run the functions.
    fn handler(&mut self, s: &Scope, depth: usize) -> String {
        let (e, op) = self.r.pick(&[("E", "op"), ("F", "oq")]);
        let mut clause: Vec<String> = (0..=self.r.below(2)).map(|_| self.simple(s)).collect();
        if self.r.chance(80) {
            let at = self.r.below(clause.len() + 1);
            clause.insert(at, "resume(())".to_string());
        }
        let mut body = Vec::new();
        if self.r.chance(30) {
            body.push(self.simple(s));
        }
        body.push(self.r.pick(&[format!("{op}()"), format!("go(|| {op}())")]));
        if self.r.chance(50) {
            body.extend(self.seq(depth + 1, s));
        }
        format!(
            "handle {e} {{ fn {op}() {{ {} }} }} in {{ {}; () }}",
            clause.join("; "),
            body.join("; ")
        )
    }

    /// The statements of a closure or of a handled body.
    fn seq(&mut self, depth: usize, s: &Scope) -> Vec<String> {
        let mut s = s.clone();
        let mut out = Vec::new();
        for _ in 0..=self.r.below(4 - depth) {
            let r = self.r.below(100);
            let x = self.name();
            if r < 25 {
                out.push(format!("let {x} = &{}[0]", self.list()));
                s.refs.push(x);
            } else if r < 37 && !s.refs_of.is_empty() {
                let f = self.r.pick(&s.refs_of);
                let v = self.r.pick(&[format!("{f}()"), format!("get({f})")]);
                out.push(format!("let {x} = {v}"));
                s.refs.push(x);
            } else if r < 70 && depth < 2 {
                out.push(self.handler(&s, depth));
            } else if r < 76 && !s.refs_of.is_empty() {
                out.push(format!(
                    "handle R {{ fn get0() {{ resume({}()) }} }} in {{ let {x} = get0(); {}; print({x}.n) }}",
                    self.r.pick(&s.refs_of),
                    self.simple(&s)
                ));
            } else if r < 80 && !s.acts.is_empty() {
                out.push(format!(
                    "let {x} = handle G {{ fn hand() {{ resume({}) }} }} in {{ hand() }}",
                    self.r.pick(&s.acts)
                ));
                s.acts.push(x);
            } else if (85..90).contains(&r) {
                out.push(format!("if k {{ {}; () }}", self.simple(&s)));
            } else if (90..95).contains(&r) && depth < 2 {
                out.push(format!("let {x} = || {{ {}; () }}", self.simple(&s)));
                s.acts.push(x);
            } else {
                out.push(self.simple(&s));
            }
        }
        for x in &s.refs {
            if self.r.chance(55) {
                out.push(format!("print({x}.n)"));
            }
        }
        out
    }
}

/// The program of `seed`, and its kind for the report.
fn program(seed: u64) -> (String, String) {
    let mut g = Gen {
        r: Rng(seed),
        names: 0,
    };
    let mut q = Vec::new();
    let mut s = Scope::default();
    if g.r.chance(35) {
        q.push(format!("let o = &{}[0]", g.list()));
        s.refs.push("o".to_string());
    }
    let one = vec!["g".to_string()];
    let kind = match g.r.below(10) {
        0..=5 => {
            let (f, get) = g.r.pick(&GIVERS);
            s.acts = one;
            let body = g.seq(0, &s).join("; ");
            let v = g.act();
            q.push(format!("{f}(|y| {{ let g = {get}; {body}; () }}, {v})"));
            f
        }
        6 | 7 => {
            let (f, get) = g.r.pick(&REF_GIVERS);
            s.refs_of = one;
            let body = g.seq(0, &s).join("; ");
            let v = g.ref_of();
            q.push(format!("{f}(|y| {{ let g = {get}; {body}; () }}, {v})"));
            f
        }
        _ => {
            let f = g.r.pick(&["two", "two_swapped"]);
            s.acts = vec!["g".to_string(), "j".to_string()];
            let body = g.seq(0, &s).join("; ");
            let (v, w) = (g.act(), g.act());
            q.push(format!("{f}(|g, j| {{ {body}; () }}, {v}, {w})"));
            f
        }
    };
    if !s.refs.is_empty() && g.r.chance(40) {
        q.push("print(o.n)".to_string());
    }
    let src = format!(
        "{HEAD}fn case(k: bool) {{\n    let s = Q {{ a: [p(4)], b: [p(6)] }}; let u: Vec<P> = [p(1)]; {}; ()\n}}\nfn main() {{ case(true); case(false) }}\n",
        q.join("; ")
    );
    (src.replace("; ", "\n    "), kind.to_string())
}

/// The cases and their outcomes, computed one time for the tests.
fn outcomes() -> &'static [(Case, Outcome)] {
    static ALL: OnceLock<Vec<(Case, Outcome)>> = OnceLock::new();
    ALL.get_or_init(|| seeded::outcomes("PARAM_CLOSURE_VALUES", COUNT, program))
}

#[test]
fn each_fault_of_a_closure_that_gets_a_function_is_an_error() {
    seeded::assert_faults("PARAM_CLOSURE_VALUES", outcomes());
}

/// The most bodies of the cases that have no proof while the checker accepts
/// their function (the soundness gap of track P), at the last count. When a
/// change closes a part of the gap, decrease the count.
/// The function values of calls and scopes in the mirror (PR #402) close
/// 49 bodies: 157.
/// The versions of enum values with other places (program 371: wide
/// closure families with makers, wider copies) close 104 more: 53.
const GAP_BODIES: usize = 53;

/// The proof coverage of the cases: the count of the bodies in the gap must
/// not grow.
#[test]
fn the_proof_gap_of_the_closures_that_get_functions_does_not_grow() {
    let gap = seeded::gap("PARAM_CLOSURE_VALUES", outcomes());
    assert_eq!(
        gap, GAP_BODIES,
        "the soundness gap of the closures changes: {gap}, at most {GAP_BODIES}"
    );
}

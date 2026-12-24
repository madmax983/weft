//! A generated differential test of the checker for values that hold more
//! than one closure.
//!
//! A closure that owns a linear value must run one time. When a tuple or a
//! `Vec` holds two closures, a run of one of them leaves the other one, and
//! the type `fn()` does not say that a linear value goes away with it. Each
//! case makes such a container from a random list of closures:
//!
//! - a closure that owns a linear value, or a closure that runs one;
//! - the result of a maker function (two calls of one maker give two closures
//!   with the same code);
//! - a plain function.
//!
//! The container comes from a literal, from pushes, from a callee that pushes
//! or from a result. Then it goes through zero to two carriers (a generic
//! function, a struct, a tuple, a task, a closure that gives it back). At the
//! end, one or two statements run a closure of it, some of them in a frame: an
//! element, the last element, all of them, a callee that runs one, a callee
//! that gives one back, a callee that drops one.
//!
//! The run and the report are those of `carrier_values.rs`
//! (`differential/seeded.rs`): each program where the oracle finds a fault
//! must have a checker error. `CLOSURE_VALUES_FROM` and
//! `CLOSURE_VALUES_COUNT` select other seeds, `CLOSURE_VALUES_FP=1` prints
//! each false positive, and `CLOSURE_VALUES_GAP=1` prints each body of the
//! proof gap.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{self, Case, Outcome, Rng};
use std::sync::OnceLock;

/// The number of programs.
const COUNT: u64 = 6_000;

const HEAD: &str = "struct G<T> { x: T }
linear struct Tx { id: u64 }
    on abort = rollback
fn rollback(t: Tx) { let Tx(i) = t }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn noop() { }
fn make(n: u64) -> fn() { let t = begin(n); || rollback(t) }
fn id<T>(x: T) -> T { x }
fn mk_g<T>(x: T) -> G<T> { G { x: x } }
fn put<T>(v: &Vec<T>, x: T) / mut(v) { v.push(x) }
fn put2(v: &Vec<fn()>, f: fn(), g: fn()) / mut(v) { v.push(f); v.push(g) }
fn put_made(v: &Vec<fn()>, n: u64) / mut(v) { v.push(make(n)) }
fn both(f: fn(), g: fn()) -> Vec<fn()> { [f, g] }
fn made() -> Vec<fn()> { [make(5), make(6)] }
fn made_pair() -> (fn(), fn()) { (make(5), make(6)) }
fn apply(f: fn()) { f() }
fn hold(f: fn()) { }
fn run0(w: &Vec<fn()>) { let q = w[0]; q() }
fn run_owned(w: Vec<fn()>) { let q = w[0]; q() }
fn run_pair(p: (fn(), fn())) { let (a, b) = p; a(); b() }
fn run_left(p: (fn(), fn())) { let (a, b) = p; a() }
fn at(w: &Vec<fn()>, i: usize) -> fn() { w[i] }
fn at_owned(w: Vec<fn()>) -> fn() { w[0] }
fn left(p: (fn(), fn())) -> fn() { p.0 }
fn swap(p: (fn(), fn())) -> (fn(), fn()) { let (a, b) = p; (b, a) }
fn drain(w: &Vec<fn()>) / mut(w) { while w.len() > 0 { match w.pop() { Some(f) => f(), None => () } } }
effect N { fn n() }
effect P { fn p(f: fn()) }
";

/// A frame around a statement `{}`.
const FRAMES: [&str; 8] = [
    "if c { {} }",
    "apply(|| { {} })",
    "handle N { fn n() { {}; resume(()) } } in { n() }",
    "handle N { fn n() { resume(()) } } in { n(); {} }",
    "scope { s => let h = s.spawn(|| { {} }); h.join() }",
    "{ {} }",
    "for i in 0..1 { {} }",
    "handle P { fn p(f) { f(); resume(()) } } in { {}; p(noop) }",
];

/// The carriers of a `Vec` of closures: `$x` is the value before, `$y` the
/// value after.
const VEC_CARRIERS: [&str; 7] = [
    "let $y = id($x)",
    "let $y = $x",
    "let g$y = G { x: $x }\n    let $y = g$y.x",
    "let g$y = mk_g($x)\n    let $y = g$y.x",
    "let $y = scope { s => let h = s.spawn(|| $x); h.join() }",
    "let c$y = || $x\n    let $y = c$y()",
    "let ($y, z$y) = ($x, 1)",
];

/// The runs of a closure of a `Vec` `$x`: `$y` is a new name, `$i` an
/// index.
const VEC_RUNS: [&str; 12] = [
    "let $y = $x[$i]; $y()",
    "let $y = $x[0]; $y()",
    "run0(&$x)",
    "run_owned($x)",
    "match $x.pop() { Some(f) => f(), None => () }",
    "let $y = at(&$x, $i); $y()",
    "let $y = at_owned($x); $y()",
    "drain(&$x)",
    "let $y = $x[0]; let r$y = $x[1]; $y(); r$y()",
    "hold($x[0])",
    "apply($x[0])",
    "apply($x[$i])",
];

/// The carriers of a pair of closures.
const PAIR_CARRIERS: [&str; 5] = [
    "let $y = swap($x)",
    "let $y = id($x)",
    "let $y = ($x.1, $x.0)",
    "let $y = scope { s => let h = s.spawn(|| $x); h.join() }",
    "let c$y = || $x; let $y = c$y()",
];

/// The runs of a closure of a pair.
const PAIR_RUNS: [&str; 9] = [
    "let $y = $x.$i; $y()",
    "let $y = $x.0; $y()",
    "let $y = $x.1; $y()",
    "run_pair($x)",
    "run_left($x)",
    "let ($y, r$y) = $x; $y(); r$y()",
    "let ($y, _) = $x; $y()",
    "let $y = left($x); $y()",
    "apply($x.0)",
];

/// A program while the generator writes it.
struct Gen {
    rng: Rng,
    names: usize,
    lines: Vec<String>,
}

impl Gen {
    /// A new name that begins with `prefix`.
    fn name(&mut self, prefix: &str) -> String {
        self.names += 1;
        format!("{prefix}{}", self.names)
    }

    fn line(&mut self, l: impl Into<String>) {
        self.lines.push(l.into());
    }

    /// A closure: an expression.
    fn closure(&mut self) -> String {
        match self.rng.below(5) {
            0 | 1 => format!("make({})", 1 + self.rng.below(4)),
            2 => "noop".to_string(),
            3 => {
                let t = self.name("t");
                self.line(format!("let {t} = begin(1)"));
                format!("|| rollback({t})")
            }
            _ => {
                let (t, f) = (self.name("t"), self.name("f"));
                self.line(format!("let {t} = begin(1)"));
                self.line(format!("let {f} = || rollback({t})"));
                self.rng.pick(&[f.clone(), format!("|| {f}()")])
            }
        }
    }

    /// Writes the template `form` for the value `x`. Returns the new name.
    fn form(&mut self, form: &str, x: &str, frame: bool) -> String {
        let y = self.name("x");
        let i = self.rng.below(2).to_string();
        let mut l = form.replace("$x", x).replace("$y", &y).replace("$i", &i);
        if frame && self.rng.chance(40) {
            l = self.rng.pick(&FRAMES).replace("{}", &l);
        }
        self.line(l);
        y
    }

    /// A `Vec` of one to three closures: its name.
    fn vec(&mut self) -> String {
        let n = self.rng.pick(&[1, 1, 2, 2, 3]);
        let w = self.name("w");
        let kind = self.rng.below(9);
        if kind < 2 {
            let fs: Vec<String> = (0..n).map(|_| self.closure()).collect();
            self.line(format!("let {w} = [{}]", fs.join(", ")));
            return w;
        }
        if kind == 2 {
            let (f, g) = (self.closure(), self.closure());
            self.line(format!("let {w} = both({f}, {g})"));
            return w;
        }
        if kind == 3 {
            self.line(format!("let {w} = made()"));
            return w;
        }
        self.line(format!("let {w}: Vec<fn()> = Vec.new()"));
        if kind == 4 {
            self.line(format!("for i in 0..{n} {{ {w}.push(make(i)) }}"));
            return w;
        }
        if kind == 5 {
            let (f, g) = (self.closure(), self.closure());
            self.line(format!("put2(&{w}, {f}, {g})"));
            return w;
        }
        for _ in 0..n {
            let l = match kind {
                6 => format!("put_made(&{w}, 3)"),
                7 => format!("{w}.push({})", self.closure()),
                _ => format!("put(&{w}, {})", self.closure()),
            };
            self.line(l);
        }
        w
    }

    /// A pair of closures: its name.
    fn pair(&mut self) -> String {
        let p = self.name("p");
        let (f, g) = (self.closure(), self.closure());
        let e = self.rng.pick(&[
            format!("({f}, {g})"),
            "made_pair()".to_string(),
            format!("swap(({f}, {g}))"),
            format!("id(({f}, {g}))"),
        ]);
        self.line(format!("let {p} = {e}"));
        p
    }
}

/// The program of the seed `seed`, with its kind.
fn program(seed: u64) -> (String, String) {
    let mut g = Gen {
        rng: Rng(seed),
        names: 0,
        lines: Vec::new(),
    };
    let vec = g.rng.chance(60);
    let (carriers, runs): (&[&str], &[&str]) = if vec {
        (&VEC_CARRIERS, &VEC_RUNS)
    } else {
        (&PAIR_CARRIERS, &PAIR_RUNS)
    };
    let mut x = if vec { g.vec() } else { g.pair() };
    for _ in 0..g.rng.pick(&[0, 0, 1, 2]) {
        let c = g.rng.pick(carriers);
        x = g.form(c, &x, false);
    }
    for _ in 0..g.rng.pick(&[1, 1, 1, 2]) {
        let r = g.rng.pick(runs);
        g.form(r, &x, true);
    }
    let src = format!(
        "{HEAD}\nfn case(c: bool) {{\n    {}\n}}\nfn main() {{ case(true); case(false) }}\n",
        g.lines.join("\n    ")
    );
    (src, if vec { "Vec" } else { "pair" }.to_string())
}

/// The cases and their outcomes, computed one time for the tests.
fn outcomes() -> &'static [(Case, Outcome)] {
    static ALL: OnceLock<Vec<(Case, Outcome)>> = OnceLock::new();
    ALL.get_or_init(|| seeded::outcomes("CLOSURE_VALUES", COUNT, program))
}

#[test]
fn each_fault_of_a_value_with_closures_is_an_error() {
    seeded::assert_sound("CLOSURE_VALUES", outcomes());
}

/// The most bodies of the cases that have no proof while the checker accepts
/// their function (the soundness gap of track P), at the last count. When a
/// change closes a part of the gap, decrease the count.
const GAP_BODIES: usize = 1;

/// The proof coverage of the cases: the count of the bodies in the gap must
/// not grow.
#[test]
fn the_proof_gap_of_the_values_with_closures_does_not_grow() {
    let gap = seeded::gap("CLOSURE_VALUES", outcomes());
    assert_eq!(
        gap, GAP_BODIES,
        "the soundness gap of the values with closures changes: {gap}, at most {GAP_BODIES}"
    );
}

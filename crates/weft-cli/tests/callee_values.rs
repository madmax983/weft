//! A generated differential test of the checker for functions that run the
//! function values of their callers.
//!
//! The other generated tests have fixed callees and random callers. Here the
//! callees are random too: they get vectors (`w`, `x`), a function that gives
//! a reference (`f`), a function with a side effect (`g`) and a function of a
//! reference and a vector (`h`). They hold the result of `f` while they
//! change a vector, in tasks, clauses, closures and other callees. The
//! caller gives values that point into the same vector or into another one.
//!
//! The run and the report are those of `carrier_values.rs`
//! (`differential/seeded.rs`): each program where the oracle finds a fault
//! must have a checker error, and the fact oracle accepts each program that
//! the checker accepts. `CALLEE_VALUES_FROM` and `CALLEE_VALUES_COUNT` select
//! other seeds, `CALLEE_VALUES_FP=1` prints each false positive, and
//! `CALLEE_VALUES_GAP=1` prints each body of the proof gap.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{self, Case, Outcome, Rng};
use std::sync::OnceLock;

/// The number of programs.
const COUNT: u64 = 6_000;

const HEAD: &str = r"struct P { n: u64 }
struct H { f: fn() -> &P }
effect E { fn op() }
effect R { fn get0() -> &P }
fn p(n: u64) -> P { P { n: n } }
fn once1(g: fn() / clock) / async, clock { g() }
fn twice(g: fn() / clock) / async, clock { g(); g() }
fn with(q: &P, u: fn(&P) / clock) / async, clock { u(q) }
fn with_any<T>(x: T, u: fn(T) / clock) / clock { u(x) }
fn idr(q: &P) -> &P in q { q }
fn id<T>(x: T) -> T { x }
fn call0<T>(f: fn() -> T) -> T { f() }
fn by_closure<T>(f: fn() -> T) -> T { let g = || f(); g() }
fn then<T>(f: fn() -> T, g: fn() / clock) -> T / clock { let r = f(); g(); r }
fn both(q: &P, y: &Vec<P>) / mut(y) { y.push(p(7)); print(q.n) }
fn read_both(q: &P, y: &Vec<P>) { print(q.n); print(y.len()) }
fn via(h: fn(fn() -> &P) / clock, f: fn() -> &P) / clock { h(f) }
fn via_field(h: fn(H) / clock, f: fn() -> &P) / clock { h(H { f: f }) }
";

/// The names that a statement can use.
#[derive(Clone, Default)]
struct Scope {
    /// The vectors.
    vecs: Vec<String>,
    /// The functions that give a reference.
    refs_of: Vec<String>,
    /// The functions with no argument and no result.
    acts: Vec<String>,
    /// The functions of a reference and a vector.
    pairs: Vec<String>,
    /// The references.
    refs: Vec<String>,
    /// The scopes that can start a task.
    scopes: Vec<String>,
}

/// The interface of a generated callee.
struct Callee {
    name: String,
    vecs: usize,
    refs_of: bool,
    act: bool,
    pair: bool,
}

struct Gen {
    r: Rng,
    names: u32,
}

/// The statements `b` as the text of a block that gives `()`.
fn block(b: &[String]) -> String {
    let mut s = String::from("{ ");
    for x in b {
        s.push_str(x);
        s.push_str("; ");
    }
    s + "() }"
}

impl Gen {
    fn name(&mut self, p: &str) -> String {
        self.names += 1;
        format!("{p}{}", self.names)
    }

    /// From `lo` to `hi` statements. A statement can bind a reference for
    /// the statements after it.
    fn seq(&mut self, (lo, hi): (usize, usize), depth: usize, s: &Scope) -> Vec<String> {
        let n = lo + self.r.below(hi - lo + 1);
        let mut s = s.clone();
        let mut out = Vec::new();
        for _ in 0..n {
            let (text, bound) = self.stmt(depth, &s);
            out.push(text);
            s.refs.extend(bound);
        }
        out
    }

    /// A read or a change of a place.
    fn access(&mut self, s: &Scope) -> String {
        let x = self.r.below(100);
        if x < 45 && !s.refs.is_empty() {
            format!("print({}.n)", self.r.pick(&s.refs))
        } else if x < 85 {
            format!("{}.push(p(2))", self.r.pick(&s.vecs))
        } else {
            format!("print({}[0].n)", self.r.pick(&s.vecs))
        }
    }

    /// An expression that gives a reference, if the scope has one.
    fn reference(&mut self, s: &Scope) -> Option<String> {
        let x = self.r.below(100);
        if x < 55 && !s.refs_of.is_empty() {
            let f = self.r.pick(&s.refs_of);
            return Some(match self.r.below(12) {
                0 => format!("call0({f})"),
                1 => format!("by_closure({f})"),
                2 => format!("id({f}())"),
                3 => format!("[{f}()][0]"),
                4 => format!("then({f}, || {}.push(p(8)))", self.r.pick(&s.vecs)),
                _ => format!("{f}()"),
            });
        }
        if x < 75 {
            return Some(format!("&{}[0]", self.r.pick(&s.vecs)));
        }
        if s.refs.is_empty() {
            return None;
        }
        let f = self.r.pick(&["idr", "id"]);
        Some(format!("{f}({})", self.r.pick(&s.refs)))
    }

    /// One statement, and the reference that it binds.
    fn stmt(&mut self, depth: usize, s: &Scope) -> (String, Option<String>) {
        let x = self.r.below(100);
        if x < 28 {
            return (self.access(s), None);
        }
        if x < 58 {
            if let Some(e) = self.reference(s) {
                let r = self.name("r");
                return (format!("let {r} = {e}"), Some(r));
            }
        }
        if x < 68 && !s.refs.is_empty() {
            let (q, w) = (self.r.pick(&s.refs), self.r.pick(&s.vecs));
            let f = if s.pairs.is_empty() || self.r.chance(50) {
                self.r.pick(&["both", "both", "read_both"]).to_string()
            } else {
                self.r.pick(&s.pairs)
            };
            return (format!("{f}({q}, &{w})"), None);
        }
        if x < 74 && !s.acts.is_empty() {
            return (format!("{}()", self.r.pick(&s.acts)), None);
        }
        let text = if depth == 0 {
            self.access(s)
        } else {
            self.nested(depth - 1, s)
        };
        (text, None)
    }

    /// A statement with a block: a handler, a closure or a scope.
    fn nested(&mut self, depth: usize, s: &Scope) -> String {
        let mut inner = s.clone();
        match self.r.below(12) {
            0 | 1 if !s.refs_of.is_empty() => {
                let (f, r) = (self.r.pick(&s.refs_of), self.name("r"));
                inner.refs.push(r.clone());
                let b = block(&self.seq((1, 3), depth, &inner));
                format!(
                    "handle R {{ fn get0() {{ resume({f}()) }} }} in {{ let {r} = get0(); {}",
                    &b[2..]
                )
            }
            2..=4 => {
                let mut clause = self.seq((0, 1), depth, s);
                clause.push("resume(())".to_string());
                clause.extend(self.seq((0, 1), depth, s));
                let mut body = self.seq((0, 1), depth, s);
                body.push("op()".to_string());
                body.extend(self.seq((0, 1), depth, s));
                format!(
                    "handle E {{ fn op() {} }} in {}",
                    block(&clause),
                    block(&body)
                )
            }
            5 => {
                let f = self.r.pick(&["once1", "twice"]);
                format!("{f}(|| {})", block(&self.seq((1, 2), depth, s)))
            }
            6 if !s.refs.is_empty() => {
                let (q, r) = (self.r.pick(&s.refs), self.name("r"));
                inner.refs.push(r.clone());
                let f = self.r.pick(&["with", "with_any"]);
                let b = block(&self.seq((1, 2), depth, &inner));
                format!("{f}({q}, |{r}| {b})")
            }
            7 if !s.refs_of.is_empty() => {
                let (f, k) = (self.r.pick(&s.refs_of), self.name("k"));
                inner.refs_of.push(k.clone());
                let b = block(&self.seq((1, 3), depth, &inner));
                if self.r.chance(50) {
                    format!("via(|{k}| {b}, {f})")
                } else {
                    let h = self.name("h");
                    format!("via_field(|{h}| {{ let {k} = {h}.f; {}, {f})", &b[2..])
                }
            }
            8..=10 if !s.scopes.is_empty() => {
                let scope = self.r.pick(&s.scopes);
                inner.scopes.clear();
                let b = block(&self.seq((1, 2), depth, &inner));
                if self.r.chance(50) {
                    return format!("{scope}.spawn(|| {b})");
                }
                let t = self.name("t");
                let mut out = format!("let {t} = {scope}.spawn(|| {b}); ");
                for x in self.seq((0, 1), depth, s) {
                    out += &(x + "; ");
                }
                out + &t + ".join()"
            }
            _ => {
                let n = self.name("s");
                inner.scopes.push(n.clone());
                let b = block(&self.seq((1, 3), depth, &inner));
                format!("scope {{ {n} => {}", &b[2..])
            }
        }
    }

    /// A call of `c` with values of the scope `s` or with new closures.
    fn call(&mut self, c: &Callee, s: &Scope) -> String {
        let mut vecs = s.vecs.clone();
        let mut args = Vec::new();
        for _ in 0..c.vecs {
            let i = self.r.below(vecs.len());
            args.push(if vecs.len() > 1 {
                vecs.remove(i)
            } else {
                vecs[i].clone()
            });
        }
        for a in &mut args {
            a.insert(0, '&');
        }
        let v = self.r.pick(&s.vecs);
        if c.refs_of {
            args.push(if !s.refs_of.is_empty() && self.r.chance(60) {
                self.r.pick(&s.refs_of)
            } else {
                format!("|| &{v}[0]")
            });
        }
        let v = self.r.pick(&s.vecs);
        if c.act {
            args.push(if !s.acts.is_empty() && self.r.chance(60) {
                self.r.pick(&s.acts)
            } else {
                match self.r.below(3) {
                    0 => format!("|| {v}.push(p(3))"),
                    1 => format!("|| print({v}[0].n)"),
                    _ => "|| ()".to_string(),
                }
            });
        }
        if c.pair {
            args.push(if !s.pairs.is_empty() && self.r.chance(60) {
                self.r.pick(&s.pairs)
            } else {
                let all = [
                    "|a, b| both(a, b)",
                    "|a, b| read_both(a, b)",
                    "|a, b| { b.push(p(9)) }",
                    "|a, b| print(a.n)",
                ];
                self.r.pick(&all).to_string()
            });
        }
        format!("{}({})", c.name, args.join(", "))
    }

    /// A callee with the name `name`. It can call `earlier`.
    fn callee(&mut self, name: &str, earlier: Option<&Callee>) -> (Callee, String) {
        let refs_of = self.r.chance(75);
        let c = Callee {
            name: name.to_string(),
            vecs: 1 + usize::from(self.r.chance(33)),
            refs_of,
            act: !refs_of || self.r.chance(60),
            pair: self.r.chance(30),
        };
        let one =
            |on: bool, n: &str| -> Vec<String> { on.then(|| n.to_string()).into_iter().collect() };
        let s = Scope {
            vecs: ["w", "x"][..c.vecs]
                .iter()
                .map(ToString::to_string)
                .collect(),
            refs_of: one(c.refs_of, "f"),
            acts: one(c.act, "g"),
            pairs: one(c.pair, "h"),
            ..Scope::default()
        };
        let mut params: Vec<String> = s.vecs.iter().map(|w| format!("{w}: &Vec<P>")).collect();
        params.extend(s.refs_of.iter().map(|f| format!("{f}: fn() -> &P")));
        params.extend(s.acts.iter().map(|g| format!("{g}: fn() / clock")));
        params.extend(s.pairs.iter().map(|h| format!("{h}: fn(&P, &Vec<P>)")));
        let muts: Vec<String> = s.vecs.iter().map(|w| format!("mut({w})")).collect();
        let mut body = self.seq((2, 4), 2, &s);
        if let Some(e) = earlier.filter(|_| self.r.chance(60)) {
            let at = self.r.below(body.len() + 1);
            let call = self.call(e, &s);
            body.insert(at, call);
        }
        let text = format!(
            "fn {name}({}) / {}, async, clock {}\n",
            params.join(", "),
            muts.join(", "),
            block(&body)
        );
        (c, text)
    }
}

/// The program of seed `seed`, and its kind: the parameters of the callee.
fn program(seed: u64) -> (String, String) {
    let mut g = Gen {
        r: Rng(seed),
        names: 0,
    };
    let (mut c, mut text) = g.callee("c0", None);
    if g.r.chance(33) {
        let (d, more) = g.callee("c1", Some(&c));
        text += &more;
        c = d;
    }
    let s = Scope {
        vecs: ["v", "u", "z"].map(str::to_string).to_vec(),
        ..Scope::default()
    };
    let mut body = g.seq((0, 1), 1, &s);
    body.push(g.call(&c, &s));
    body.extend(g.seq((0, 1), 0, &s));
    let kind = format!(
        "{} vectors{}{}{}",
        c.vecs,
        if c.refs_of { ", f" } else { "" },
        if c.act { ", g" } else { "" },
        if c.pair { ", h" } else { "" }
    );
    let vecs = "let v: Vec<P> = [p(1)]; let u: Vec<P> = [p(1)]; let z: Vec<P> = [p(1)]";
    let src = format!(
        "{HEAD}{text}fn main() / async, clock {{ {vecs}; {}\n",
        &block(&body)[2..]
    );
    (src.replace("; ", "\n    "), kind)
}

/// The cases and their outcomes, computed one time for the tests.
fn outcomes() -> &'static [(Case, Outcome)] {
    static ALL: OnceLock<Vec<(Case, Outcome)>> = OnceLock::new();
    ALL.get_or_init(|| seeded::outcomes("CALLEE_VALUES", COUNT, program))
}

#[test]
fn each_fault_of_a_value_that_a_callee_runs_is_an_error() {
    seeded::assert_sound("CALLEE_VALUES", outcomes());
}

/// The most bodies of the cases that have no proof while the checker accepts
/// their function (the soundness gap of track P), at the last count. When a
/// change closes a part of the gap, decrease the count. The function values
/// of calls and scopes in the mirror (PR #402) close 84 bodies: 382. A
/// refusal of one function for a task of code of a caller keeps the proofs
/// of the other functions (`transfer::note_task_run`): 1.
const GAP_BODIES: usize = 1;

/// The proof coverage of the cases: the count of the bodies in the gap must
/// not grow.
#[test]
fn the_proof_gap_of_the_values_that_a_callee_runs_does_not_grow() {
    let gap = seeded::gap("CALLEE_VALUES", outcomes());
    assert_eq!(
        gap, GAP_BODIES,
        "the soundness gap of the callees changes: {gap}, at most {GAP_BODIES}"
    );
}

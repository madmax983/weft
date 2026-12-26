//! A differential test of the checker for closures that share the variable
//! that they change.
//!
//! A copy of a closure (`let g = f`) shares the variables of the closure,
//! also after the function or the clause that made the closure ends. A
//! random program makes such closures, gives them to functions, structs and
//! vectors, and runs two of them at the same time or one after the other. A
//! data race that the oracle finds must be an error of the checker.
//!
//! `SHARED_CLOSURE_STATE_FROM` and `SHARED_CLOSURE_STATE_COUNT` select other
//! seeds (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes_with, Rng};

/// The types and the functions of each program.
const HEAD: &str = r"struct Pr { a: fn(), b: fn() }
effect Gs { fn gs(n: u64) -> fn() }
effect Gm { fn gm(n: u64) -> fn() -> fn() }
effect Gp { fn gp(n: u64) -> Pr }
fn inc(n: u64) -> fn() {
    let z = n
    || { z = z + 1 }
}
fn show(n: u64) -> fn() {
    let z = n
    || print(z)
}
fn both(n: u64) -> Pr {
    let z = n
    Pr { a: || { z = z + 1 }, b: || print(z) }
}
fn reads(n: u64) -> Pr {
    let z = n
    Pr { a: || print(z), b: || print(z) }
}
fn apart(n: u64) -> Pr {
    let z = n
    let y = n
    Pr { a: || { z = z + 1 }, b: || { y = y + 1 } }
}
fn deep(n: u64) -> fn() -> fn() {
    let z = n
    || { || { z = z + 1 } }
}
fn fresh(n: u64) -> fn() -> fn() {
    || {
        let z = n
        || { z = z + 1 }
    }
}
fn id<T>(x: T) -> T { x }
fn dup(f: fn()) -> Pr { Pr { a: f, b: f } }
fn wrap(f: fn()) -> fn() { || f() }
fn pick(k: bool, f: fn(), g: fn()) -> fn() { if k { f } else { g } }
fn swap(p: Pr) -> Pr { Pr { a: p.b, b: p.a } }
fn mix(f: fn(), g: fn()) -> fn() {
    || {
        f()
        g()
    }
}
fn put(v: &Vec<fn()>, f: fn()) { v.push(f) }
fn run(f: fn()) { f() }
fn par(f: fn(), g: fn()) / async {
    scope { s =>
        let t = s.spawn(|| f())
        g()
        t.join()
    }
}
fn late(f: fn(), g: fn()) / async {
    scope { s =>
        let t = s.spawn(|| f())
        t.join()
        g()
    }
}
";

/// The writer of one program.
struct Gen {
    rng: Rng,
    names: usize,
    /// The variables of type `fn()`, `fn() -> fn()`, `Pr` and `Vec<fn()>`.
    fns: Vec<String>,
    makers: Vec<String>,
    pairs: Vec<String>,
    lists: Vec<String>,
}

impl Gen {
    fn name(&mut self, x: &str) -> String {
        self.names += 1;
        format!("{x}{}", self.names)
    }

    /// `let x = e`, where `x` is a new name.
    fn bind(&mut self, x: &str, e: &str) -> (String, String) {
        let x = self.name(x);
        let line = format!("let {x} = {e}");
        (x, line)
    }

    fn number(&mut self) -> usize {
        self.rng.below(9)
    }

    /// A function value.
    fn value(&mut self) -> String {
        let mut all = Vec::new();
        for _ in 0..4 {
            all.extend(self.fns.iter().cloned());
        }
        for p in &self.pairs {
            all.push(format!("{p}.a"));
            all.push(format!("{p}.b"));
        }
        if all.is_empty() {
            let n = self.number();
            return format!("inc({n})");
        }
        self.rng.pick(&all)
    }

    /// A function value that a function, a closure or a branch gives.
    fn derived(&mut self) -> String {
        let (a, b) = (self.value(), self.value());
        match self.rng.below(8) {
            2 => format!("id({a})"),
            3 => format!("wrap({a})"),
            4 => format!("pick(k, {a}, {b})"),
            5 => format!("mix({a}, {b})"),
            6 if !a.contains(['(', '.']) => format!("|| {a}()"),
            7 => format!("if k {{ {a} }} else {{ {b} }}"),
            _ => a,
        }
    }

    fn pair(&mut self) -> String {
        let n = self.number();
        let f = self.value();
        let mut all = vec![
            format!("both({n})"),
            format!("reads({n})"),
            format!("apart({n})"),
            format!("gp({n})"),
            format!("dup({f})"),
            format!("dup({f})"),
        ];
        all.extend(self.pairs.iter().map(|p| format!("swap({p})")));
        self.rng.pick(&all)
    }

    fn stmt(&mut self) -> Vec<String> {
        let n = self.number();
        match self.rng.below(24) {
            0..=2 => {
                let e = self.rng.pick(&["inc", "inc", "inc", "show", "gs", "gs"]);
                let (f, line) = self.bind("f", &format!("{e}({n})"));
                self.fns.push(f);
                vec![line]
            }
            3 | 4 => {
                let e = self.pair();
                let (p, line) = self.bind("p", &e);
                self.pairs.push(p);
                vec![line]
            }
            5 => {
                let e = self.rng.pick(&["deep", "fresh", "gm"]);
                let (m, line) = self.bind("m", &format!("{e}({n})"));
                self.makers.push(m);
                vec![line]
            }
            6 | 7 if !self.makers.is_empty() => {
                let m = self.rng.pick(&self.makers);
                let (f, line) = self.bind("f", &format!("{m}()"));
                self.fns.push(f);
                vec![line]
            }
            8..=13 => {
                let e = self.derived();
                let (f, line) = self.bind("f", &e);
                self.fns.push(f);
                vec![line]
            }
            14 => {
                let (a, b) = (self.value(), self.value());
                let e = self.rng.pick(&[format!("[{a}]"), format!("[{a}, {b}]")]);
                let (v, line) = self.bind("v", &e);
                self.lists.push(v);
                vec![line]
            }
            15 if !self.lists.is_empty() => {
                let v = self.rng.pick(&self.lists);
                let (f, line) = self.bind("f", &format!("{v}[0]"));
                self.fns.push(f);
                vec![line]
            }
            16 if !self.lists.is_empty() => {
                let (v, f) = (self.rng.pick(&self.lists), self.value());
                vec![format!("put(&{v}, {f})")]
            }
            // A new closure only: a cycle of closures runs with no end.
            17 if !self.fns.is_empty() => {
                let f = self.rng.pick(&self.fns);
                let e = self.rng.pick(&["inc", "gs"]);
                vec![format!("{f} = {e}({n})")]
            }
            18 => {
                let (z, first) = self.bind("z", &n.to_string());
                let (f, line) = self.bind("f", &format!("|| {{ {z} = {z} + 1 }}"));
                self.fns.push(f);
                vec![first, line]
            }
            _ => vec![format!("run({})", self.value())],
        }
    }

    /// Runs two values, at the same time or one after the other.
    fn runs(&mut self) -> Vec<String> {
        let (a, b) = (self.value(), self.value());
        let call = |x: &str| {
            if x.contains(['(', '.']) {
                format!("run({x})")
            } else {
                format!("{x}()")
            }
        };
        let kind = self.rng.below(8);
        if kind < 2 {
            let f = self.rng.pick(&["par", "par", "late"]);
            return vec![format!("{f}({a}, {b})")];
        }
        if kind < 4 {
            return vec![format!("fork(|| {}, || {})", call(&a), call(&b))];
        }
        let (t, start) = self.bind("t", &format!("s.spawn(|| {})", call(&a)));
        let join = format!("{t}.join()");
        let mut lines = vec!["scope { s =>".to_string(), start];
        match kind {
            4 => {
                lines.push(format!("s.spawn(|| {})", call(&b)));
                lines.push("()".to_string());
                lines.push(join);
            }
            5 => lines.extend([join, call(&b)]),
            _ => lines.extend([call(&b), join]),
        }
        lines.push("}".to_string());
        lines
    }
}

/// The handlers of the operations that `body` performs, around `body`.
fn handled(body: &str, reads: bool) -> String {
    let read = if reads { "print(z)" } else { "()" };
    let clauses = [
        ("Gs", "gs", "|| { z = z + 1 }", read),
        ("Gm", "gm", "|| { || { z = z + 1 } }", "()"),
        (
            "Gp",
            "gp",
            "Pr { a: || { z = z + 1 }, b: || print(z) }",
            "()",
        ),
    ];
    let mut out = body.to_string();
    for (effect, op, value, last) in clauses {
        if body.contains(&format!("{op}(")) {
            out = format!(
                "handle {effect} {{\nfn {op}(n) {{\nlet z = n\nresume({value})\n{last}\n}}\n}} in {{\n{out}\n}}"
            );
        }
    }
    out
}

/// The program of `seed`, and its kind.
fn program(seed: u64) -> (String, String) {
    let mut g = Gen {
        rng: Rng(seed),
        names: 0,
        fns: Vec::new(),
        makers: Vec::new(),
        pairs: Vec::new(),
        lists: Vec::new(),
    };
    let count = g.rng.pick(&[2, 3, 4, 5, 6, 7]);
    let mut lines = Vec::new();
    for _ in 0..count {
        lines.extend(g.stmt());
    }
    lines.extend(g.runs());
    if g.rng.chance(30) {
        lines.extend(g.runs());
    }
    // A `fork` has a pair as its value.
    lines.push("()".to_string());
    let reads = g.rng.chance(50);
    let body = handled(&lines.join("\n"), reads);
    let src = format!(
        "{HEAD}fn case(k: bool) {{\n{body}\n}}\nfn main() {{\ncase(true)\ncase(false)\n}}\n"
    );
    (src, format!("{count} statements"))
}

#[test]
fn a_race_of_two_copies_of_a_closure_is_an_error() {
    let results = outcomes_with("SHARED_CLOSURE_STATE", 4000, 2, program);
    assert_sound("SHARED_CLOSURE_STATE", &results);
}

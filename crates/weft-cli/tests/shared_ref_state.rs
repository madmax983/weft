//! A differential test of the checker for closures that share a variable that
//! holds a reference.
//!
//! A function or a clause gives back a closure that keeps a reference in its
//! variable. A later run of the closure, or of a copy of it, gives back that
//! reference, or puts another one there. A random program makes such
//! closures, runs them and changes the lists that they point into, also in a
//! task. A read of a freed cell or a data race that the oracle finds must be
//! an error of the checker.
//!
//! `SHARED_REF_STATE_FROM` and `SHARED_REF_STATE_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes_with, Rng};

/// The types and the functions of each program.
const HEAD: &str = r"struct P { n: u64 }
struct Pr { a: fn(&P) -> &P, b: fn(&P) -> &P }
effect Gs { fn gs(q: &P) -> fn(&P) -> &P }
effect Gp { fn gp(q: &P) -> Pr }
fn p(n: u64) -> P { P { n: n } }
fn swap(q: &P) -> fn(&P) -> &P {
    let r = q
    |x: &P| {
        let o = r
        r = x
        o
    }
}
fn get(q: &P) -> fn(&P) -> &P {
    let r = q
    |x: &P| r
}
fn set(q: &P) -> fn(&P) -> &P {
    let r = q
    |x: &P| {
        r = x
        x
    }
}
fn cell(q: &P) -> Pr {
    let r = q
    Pr { a: |x: &P| { r = x
        x }, b: |x: &P| r }
}
fn two(q: &P) -> Pr {
    let r = q
    let u = q
    Pr { a: |x: &P| { let o = r
        r = u
        u = x
        o }, b: |x: &P| u }
}
fn deep(q: &P) -> fn() -> fn(&P) -> &P {
    let r = q
    || { |x: &P| { let o = r
        r = x
        o } }
}
fn id<T>(x: T) -> T { x }
fn wrap(f: fn(&P) -> &P) -> fn(&P) -> &P { |x: &P| f(x) }
fn pick(k: bool, f: fn(&P) -> &P, g: fn(&P) -> &P) -> fn(&P) -> &P { if k { f } else { g } }
fn comp(f: fn(&P) -> &P, g: fn(&P) -> &P) -> fn(&P) -> &P { |x: &P| f(g(x)) }
fn run(f: fn(&P) -> &P, x: &P) {
    f(x)
    ()
}
fn call<A, B>(f: fn(A) -> B, x: A) -> B { f(x) }
fn keep(f: fn(&P) -> &P, x: &P) -> fn(&P) -> &P {
    f(x)
    f
}
fn show(f: fn(&P) -> &P, x: &P) {
    let y = f(x)
    print(y.n)
}
";

/// The writer of one program.
struct Gen {
    rng: Rng,
    names: usize,
    /// The variables of type `fn(&P) -> &P`, `fn() -> fn(&P) -> &P`, `Pr` and
    /// `&P`.
    fns: Vec<String>,
    makers: Vec<String>,
    pairs: Vec<String>,
    refs: Vec<String>,
}

impl Gen {
    /// `let x = e`, where `x` is a new name.
    fn bind(&mut self, x: &str, e: &str) -> (String, String) {
        self.names += 1;
        let x = format!("{x}{}", self.names);
        let line = format!("let {x} = {e}");
        (x, line)
    }

    fn list(&mut self) -> &'static str {
        self.rng.pick(&["v", "w"])
    }

    /// A reference to an element of a list.
    fn place(&mut self) -> String {
        let mut all = vec!["&v[0]".to_string(), "&w[0]".to_string()];
        all.extend(self.refs.iter().chain(&self.refs).cloned());
        self.rng.pick(&all)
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
            return format!("swap({})", self.place());
        }
        self.rng.pick(&all)
    }

    /// `let f = e` for a function value `e`.
    fn new_fn(&mut self, e: &str) -> Vec<String> {
        let (f, line) = self.bind("f", e);
        self.fns.push(f);
        vec![line]
    }

    fn stmt(&mut self) -> Vec<String> {
        let place = self.place();
        match self.rng.below(24) {
            0..=2 => {
                let e = self.rng.pick(&["swap", "swap", "get", "set", "gs", "gs"]);
                self.new_fn(&format!("{e}({place})"))
            }
            3 | 4 => {
                let e = self.rng.pick(&["cell", "cell", "two", "gp"]);
                let (p, line) = self.bind("p", &format!("{e}({place})"));
                self.pairs.push(p);
                vec![line]
            }
            5 => {
                let (m, line) = self.bind("m", &format!("deep({place})"));
                self.makers.push(m);
                vec![line]
            }
            6 | 7 if !self.makers.is_empty() => {
                let m = self.rng.pick(&self.makers);
                self.new_fn(&format!("{m}()"))
            }
            8..=11 => {
                let (a, b) = (self.value(), self.value());
                let e = match self.rng.below(7) {
                    0 => format!("id({a})"),
                    1 => format!("wrap({a})"),
                    2 => format!("pick(k, {a}, {b})"),
                    3 => format!("comp({a}, {b})"),
                    4 => format!("keep({a}, {place})"),
                    _ => a,
                };
                self.new_fn(&e)
            }
            12 => {
                let (z, first) = self.bind("z", &place);
                let f = format!("|x: &P| {{\nlet o = {z}\n{z} = x\no\n}}");
                let mut lines = vec![first];
                lines.extend(self.new_fn(&f));
                lines
            }
            13..=15 => {
                let f = self.value();
                let e = if f.contains(['.', '(']) {
                    format!("call({f}, {place})")
                } else {
                    format!("{f}({place})")
                };
                let (q, line) = self.bind("q", &e);
                self.refs.push(q);
                vec![line]
            }
            16 if !self.refs.is_empty() => {
                vec![format!("print({}.n)", self.rng.pick(&self.refs))]
            }
            17..=19 => {
                let l = self.list();
                vec![format!("{l}.push(p(7))")]
            }
            _ => {
                let f = self.value();
                let to = self.rng.pick(&["run", "run", "show"]);
                vec![format!("{to}({f}, {place})")]
            }
        }
    }

    /// Code that reads a place through a closure or a result, or changes it.
    fn access(&mut self, change: bool) -> String {
        if change && self.rng.chance(50) {
            return format!("{}[0].n = 6", self.list());
        }
        if !change && !self.refs.is_empty() && self.rng.chance(30) {
            return format!("print({}.n)", self.rng.pick(&self.refs));
        }
        let to = self.rng.pick(&["show", "show", "run"]);
        format!("{to}({}, {})", self.value(), self.place())
    }

    /// The last code: a change and a read, one after the other or at the same
    /// time.
    fn end(&mut self) -> Vec<String> {
        if self.rng.chance(45) {
            let mut lines = Vec::new();
            if self.rng.chance(60) {
                lines.push(format!("{}.push(p(9))", self.list()));
            }
            lines.push(self.access(false));
            return lines;
        }
        let (mut a, mut b) = (self.access(false), self.access(true));
        if self.rng.chance(50) {
            std::mem::swap(&mut a, &mut b);
        }
        let join = "t.join()".to_string();
        let body = if self.rng.chance(15) {
            [join, b]
        } else {
            [b, join]
        };
        let mut lines = vec![
            "scope { s =>".to_string(),
            format!("let t = s.spawn(|| {a})"),
        ];
        lines.extend(body);
        lines.push("}".to_string());
        lines
    }
}

/// The handlers of the operations that `body` performs, around `body`.
fn handled(rng: &mut Rng, body: &str) -> String {
    let value = rng.pick(&["let o = r\nr = x\no", "r = x\nx"]);
    let read = rng.pick(&["()", "print(r.n)"]);
    let clauses = [
        ("Gs", "gs", format!("|x: &P| {{\n{value}\n}}"), read),
        (
            "Gp",
            "gp",
            "Pr { a: |x: &P| { r = x\nx }, b: |x: &P| r }".to_string(),
            "()",
        ),
    ];
    let mut out = body.to_string();
    for (effect, op, value, last) in clauses {
        if body.contains(&format!("{op}(")) {
            out = format!(
                "handle {effect} {{\nfn {op}(q) {{\nlet r = q\nresume({value})\n{last}\n}}\n}} in {{\n{out}\n}}"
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
        refs: Vec::new(),
    };
    let count = 3 + g.rng.below(6);
    let mut lines: Vec<String> = (0..count).flat_map(|_| g.stmt()).collect();
    lines.extend(g.end());
    lines.push("()".to_string());
    let body = handled(&mut g.rng, &lines.join("\n"));
    let lists = "let v = [p(1), p(2)]\nlet w = [p(3), p(4)]\n";
    // The lists are locals, or behind parameters.
    let (case, main) = if g.rng.chance(70) {
        (
            format!("fn case(k: bool) / async {{\n{lists}{body}\n}}\n"),
            "case(true)\ncase(false)\n".to_string(),
        )
    } else {
        (
            format!(
                "fn case(v: &Vec<P>, w: &Vec<P>, k: bool) / async, mut(v), mut(w) {{\n{body}\n}}\n"
            ),
            format!("{lists}case(&v, &w, true)\n"),
        )
    };
    (
        format!("{HEAD}{case}fn main() {{\n{main}}}\n"),
        format!("{count} statements"),
    )
}

#[test]
fn a_fault_of_a_reference_that_a_closure_keeps_is_an_error() {
    let results = outcomes_with("SHARED_REF_STATE", 4000, 2, program);
    assert_faults("SHARED_REF_STATE", &results);
}

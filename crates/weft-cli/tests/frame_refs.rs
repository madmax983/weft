//! A differential test of the checker for references into the locals of nested
//! closures and functions that a clause gets.
//!
//! A clause can read its parameter after its `resume`. Then the handled body
//! is at its end, and the locals of each closure and function that it ran are
//! gone. The operation can be in a closure in the closure that has the local,
//! in a function that the closure calls, or in a function that code runs as a
//! value. A read of such a local that the oracle finds must be an error of the
//! checker.
//!
//! `FRAME_REFS_FROM` and `FRAME_REFS_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types, the effects and the fixed functions of each program.
const HEAD: &str = r"struct S { a: Vec<u64>, n: u64 }
effect E { fn look(x: &u64) }
effect F { fn view(t: &S) }
effect P { fn poke() }
fn ms(n: u64) -> S { S { a: [n], n: n } }
fn run(g: fn()) { g() }
fn run_late(g: fn()) { let q = [1]
g()
print(q[0]) }
fn deep(g: fn()) { run(|| { g() }) }
fn back(g: fn()) -> fn() { g }
fn run_some(o: Option<fn()>) { match o { Some(g) => g(), None => () } }
fn give(g: fn(&u64)) { let q = [3]
g(&q[0]) }
fn pass(g: fn(&u64), x: &u64) { g(x) }
fn give_part(g: fn(&S)) { let q = ms(4)
g(&q) }
";

/// The names in scope.
#[derive(Clone)]
struct Scope {
    /// The references to a `u64`.
    nums: Vec<String>,
    /// The references to an `S`.
    parts: Vec<String>,
    /// The closures with no parameter.
    closures: Vec<String>,
    /// The effects that a clause handles, or that the row of the function has.
    effects: Vec<char>,
}

impl Scope {
    /// The scope of the locals `z` and `zs` of a function.
    fn new(effects: &[char]) -> Self {
        Self {
            nums: vec!["&z[0]".to_string()],
            parts: vec!["&zs".to_string()],
            closures: Vec::new(),
            effects: effects.to_vec(),
        }
    }

    /// Adds the reference `name` to an `S`.
    fn add_part(&mut self, name: &str) {
        let place = name.trim_start_matches('&');
        self.nums.push(format!("&{place}.a[0]"));
        self.parts.push(name.to_string());
    }
}

/// The writer of the statements.
struct Writer<'a> {
    rng: &'a mut Rng,
    /// The number of names made.
    made: usize,
    /// The functions that the statements call.
    fns: Vec<String>,
}

impl Writer<'_> {
    /// A new name that starts with `stem`.
    fn name(&mut self, stem: &str) -> String {
        self.made += 1;
        format!("{stem}{}", self.made)
    }

    /// One of `refs`. The last ones, of the innermost locals, are the most
    /// frequent.
    fn near(&mut self, refs: &[String]) -> String {
        let from = if self.rng.chance(70) {
            refs.len().saturating_sub(4)
        } else {
            0
        };
        self.rng.pick(&refs[from..])
    }

    /// A `let` of a local that owns a value, or of a reference.
    fn local(&mut self, sc: &mut Scope) -> String {
        let (y, n) = (self.name("y"), self.rng.below(9));
        match self.rng.below(8) {
            0 | 1 => {
                sc.nums.push(format!("&{y}[0]"));
                format!("let {y} = [{n}]")
            }
            2 => {
                sc.nums.push(format!("&{y}"));
                format!("let {y} = {n}")
            }
            3 | 4 => {
                sc.add_part(&format!("&{y}"));
                sc.nums.push(format!("&{y}.n"));
                format!("let {y} = ms({n})")
            }
            5 => {
                let old = self.near(&sc.nums);
                sc.nums.push(y.clone());
                format!("let {y} = {old}")
            }
            6 => {
                let old = self.near(&sc.parts);
                sc.add_part(&y);
                format!("let {y} = {old}")
            }
            _ => {
                let old = self.near(&sc.nums);
                sc.nums.push(y.clone());
                format!("let {y} = &z[0]\nif z[0] == 5 {{ {y} = {old} }}")
            }
        }
    }

    /// An operation of an effect of `sc`, or a read.
    fn operation(&mut self, sc: &Scope) -> String {
        if sc.effects.is_empty() {
            return format!("print({})", self.near(&sc.nums));
        }
        match self.rng.pick(&sc.effects) {
            'E' => format!("look({})", self.near(&sc.nums)),
            'F' => format!("view({})", self.near(&sc.parts)),
            _ => "poke()".to_string(),
        }
    }

    /// A run of a closure of `sc`.
    fn run(&mut self, sc: &Scope) -> String {
        let f = self.rng.pick(&sc.closures);
        match self.rng.below(4) {
            0 => format!("{f}()"),
            1 => format!("run({f})"),
            2 => format!("deep({f})"),
            _ => format!("run_late(|| {{ {f}() }})"),
        }
    }

    /// A call that gives a closure a reference.
    fn give(&mut self, depth: usize, sc: &Scope) -> String {
        let (p, kind) = (self.name("p"), self.rng.below(3));
        let mut inner = sc.clone();
        if kind == 1 {
            inner.add_part(&p);
        } else {
            inner.nums.push(p.clone());
        }
        let body = self.block(depth + 1, &inner);
        match kind {
            0 => format!("give(|{p}: &u64| {{\n{body}\n}})"),
            1 => format!("give_part(|{p}: &S| {{\n{body}\n}})"),
            _ => format!("pass(|{p}: &u64| {{\n{body}\n}}, {})", self.near(&sc.nums)),
        }
    }

    /// A call of a new function that performs through its row, or a run of it
    /// as a value.
    fn function(&mut self, depth: usize, sc: &Scope) -> String {
        let (h, given) = (self.name("h"), self.rng.chance(40));
        let mut inner = Scope::new(&sc.effects);
        if given {
            inner.nums.extend(["a".to_string(), "a".to_string()]);
        }
        let body = self.block(depth + 1, &inner);
        let mut row: Vec<String> = sc.effects.iter().map(ToString::to_string).collect();
        row.sort();
        row.dedup();
        let (row, param) = (row.join(", "), if given { "a: &u64" } else { "" });
        self.fns.push(format!(
            "fn {h}({param}) / {row} {{ let z = [5]\nlet zs = ms(6)\n{body}\n}}\n"
        ));
        if given {
            let x = self.near(&sc.nums);
            return match self.rng.below(5) {
                0 => format!("{h}({x})"),
                1 => format!("give({h})"),
                2 => format!("pass({h}, {x})"),
                3 => format!("let i{h} = {h}\ni{h}({x})"),
                _ => format!("give(|q: &u64| {{ pass({h}, q) }})"),
            };
        }
        match self.rng.below(8) {
            0 | 1 => format!("{h}()"),
            2 => format!("run({h})"),
            3 => format!("deep({h})"),
            4 => format!("let i{h} = {h}\nrun_late(i{h})"),
            5 => format!("let i{h} = [{h}]\nlet j{h} = i{h}[0]\nj{h}()"),
            6 => format!("run(back({h}))"),
            _ => format!("run_some(Some({h}))"),
        }
    }

    /// A handler with a handled body. Most clauses read the parameter after
    /// the `resume`.
    fn handle(&mut self, depth: usize, sc: &Scope) -> String {
        let effect = self.rng.pick(&['E', 'E', 'F', 'F', 'P']);
        let mut inner = sc.clone();
        let (head, read) = match effect {
            'E' => {
                inner.nums.push("x".to_string());
                ("fn look(x)", "x")
            }
            'F' => {
                inner.add_part("x");
                ("fn view(x)", "x.a[0] + x.n")
            }
            _ => ("fn poke()", "z[0]"),
        };
        let first = if self.rng.chance(30) {
            self.stmt(depth + 3, &mut inner)
        } else {
            String::new()
        };
        let mut late = if self.rng.chance(75) {
            format!("\nprint({read})")
        } else {
            String::new()
        };
        if self.rng.chance(20) {
            late = format!("{late}\n{}", self.stmt(depth + 3, &mut inner));
        }
        let mut handled = sc.clone();
        handled.effects.push(effect);
        let body = self.block(depth + 1, &handled);
        format!("handle {effect} {{ {head} {{ {first}\nresume(()){late} }} }} in {{\n{body}\n}}")
    }

    /// One to four statements in a scope of their own.
    fn block(&mut self, depth: usize, sc: &Scope) -> String {
        let mut sc = sc.clone();
        let count = 1 + self.rng.below(4);
        let lines: Vec<String> = (0..count).map(|_| self.stmt(depth, &mut sc)).collect();
        lines.join("\n")
    }

    /// A statement. A `let` adds its name to `sc`.
    fn stmt(&mut self, depth: usize, sc: &mut Scope) -> String {
        match self.rng.below(100) {
            0..=21 => self.local(sc),
            44..=49 => format!("print({})", self.near(&sc.nums)),
            50..=61 if !sc.closures.is_empty() => self.run(sc),
            50..=71 if depth < 5 => {
                let body = self.block(depth + 1, sc);
                let f = self.name("f");
                sc.closures.push(f.clone());
                let call = if self.rng.chance(60) {
                    format!("\n{f}()")
                } else {
                    String::new()
                };
                format!("let {f} = || {{\n{body}\n}}{call}")
            }
            72..=79 if depth < 5 => {
                let callee = self.rng.pick(&["run", "run_late", "deep"]);
                format!("{callee}(|| {{\n{}\n}})", self.block(depth + 1, sc))
            }
            80..=87 if depth < 5 => self.give(depth, sc),
            88..=90 if depth < 5 => {
                let (x, l) = (self.name("x"), self.name("l"));
                let mut inner = sc.clone();
                inner.add_part(&x);
                let body = self.block(depth + 1, &inner);
                format!("let {l} = [ms(1), ms(2)]\nfor {x} in {l}[] {{\n{body}\n}}")
            }
            91..=97 if depth < 5 && !sc.effects.is_empty() => self.function(depth, sc),
            98..=99 if depth < 3 => self.handle(depth, sc),
            _ => self.operation(sc),
        }
    }
}

/// The program of `seed`, and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let mut writer = Writer {
        rng: &mut rng,
        made: 0,
        fns: Vec::new(),
    };
    let body = writer.handle(0, &Scope::new(&[]));
    let kind = format!("{} functions", writer.fns.len().min(3));
    let fns = writer.fns.concat();
    let src = format!("{HEAD}{fns}fn main() {{\nlet z = [5]\nlet zs = ms(6)\n{body}\n}}\n");
    (src, kind)
}

#[test]
fn a_late_read_of_a_local_of_an_ended_frame_is_an_error() {
    let results = outcomes("FRAME_REFS", 8000, program);
    assert_faults("FRAME_REFS", &results);
}

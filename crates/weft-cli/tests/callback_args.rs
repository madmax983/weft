//! A differential test of the checker for functions that give a value to a
//! callback.
//!
//! The value is an argument (`f(a)`, also with the type of a type parameter),
//! or the result of another callback (`f(h())`). The callback can keep it. A
//! random program has random functions that take callbacks and call each other,
//! and gives them closures that keep, read, change and give back places of
//! two lists. A read of a freed cell that the oracle finds must be an error of
//! the checker.
//!
//! `CALLBACK_ARGS_FROM` and `CALLBACK_ARGS_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types and the generic functions of each program.
const HEAD: &str = r"struct P { n: u64 }
fn p(n: u64) -> P { P { n: n } }
fn id<T>(x: T) -> T { x }
fn fst<T>(x: T, y: T) -> T { x }
fn ap<X, Y>(f: fn(X) -> Y, x: X) -> Y { f(x) }
";

/// The writer of the function `c{index}`. Its parameters are `f: fn(A) -> A`,
/// `h: fn() -> A`, `t: fn()` and `a: A`.
struct Callee<'a> {
    rng: &'a mut Rng,
    /// The type `A`: a type parameter, or `&P`.
    ty: &'static str,
    /// The functions before this one that it can call, and those of them that
    /// give back an `A`.
    calls: Vec<usize>,
    gives: Vec<usize>,
    /// The locals of type `A`.
    locals: Vec<String>,
}

impl Callee<'_> {
    /// An expression of type `A`.
    fn value(&mut self, depth: usize) -> String {
        let mut all = vec!["a", "a", "h()", "h()", "h()"];
        let locals = self.locals.clone();
        all.extend(locals.iter().chain(&locals).map(String::as_str));
        if depth < 2 {
            all.extend(["f", "f", "f", "id", "ap", "fst", "closure"]);
            if !self.gives.is_empty() {
                all.push("call");
            }
        }
        let kind = self.rng.pick(&all);
        match kind {
            "f" => format!("f({})", self.value(depth + 1)),
            "id" => format!("id({})", self.value(depth + 1)),
            "ap" => format!("ap(f, {})", self.value(depth + 1)),
            "fst" => {
                let (x, y) = (self.value(depth + 1), self.value(depth + 1));
                format!("fst({x}, {y})")
            }
            "closure" => {
                let ty = self.ty;
                format!("ap(|x: {ty}| f(x), {})", self.value(depth + 1))
            }
            "call" => {
                let to = self.rng.pick(&self.gives);
                self.call(to, depth)
            }
            x => x.to_string(),
        }
    }

    /// A call of the function `c{to}`.
    fn call(&mut self, to: usize, depth: usize) -> String {
        let ty = self.ty;
        let (one, two) = (format!("|x: {ty}| f(x)"), format!("|x: {ty}| f(f(x))"));
        let f = self.rng.pick(&["f", "f", "f", &one, &two]).to_string();
        let h = self.rng.pick(&["h", "h", "h", "|| f(h())", "|| h()"]);
        let t = self.rng.pick(&["t", "t", "t", "|| t()"]);
        format!("c{to}({f}, {h}, {t}, {})", self.value(depth + 1))
    }

    fn stmt(&mut self) -> String {
        match self.rng.below(9) {
            0..=2 => {
                let name = format!("r{}", self.locals.len());
                let line = format!("let {name} = {}", self.value(0));
                self.locals.push(name);
                line
            }
            3 | 4 => format!("f({})", self.value(0)),
            5 | 6 => "t()".to_string(),
            7 if !self.calls.is_empty() => {
                let to = self.rng.pick(&self.calls);
                format!("{}\n()", self.call(to, 0))
            }
            _ => format!("if true {{ f({})\n() }}", self.value(1)),
        }
    }
}

/// The function `c{index}`. `generic` says which functions have a type
/// parameter: these give back an `A`.
fn callee(rng: &mut Rng, index: usize, generic: &[bool]) -> String {
    let own = generic[index];
    let gives: Vec<usize> = (0..index).filter(|&j| generic[j]).collect();
    let calls = if own {
        gives.clone()
    } else {
        (0..index).collect()
    };
    let ty = if own { "A" } else { "&P" };
    let mut g = Callee {
        rng,
        ty,
        calls,
        gives,
        locals: Vec::new(),
    };
    let count = 1 + g.rng.below(4);
    let mut lines: Vec<String> = (0..count).map(|_| g.stmt()).collect();
    lines.push(if own { g.value(1) } else { "()".to_string() });
    let (params, ret) = if own { ("<A>", "-> A ") } else { ("", "") };
    format!(
        "fn c{index}{params}(f: fn({ty}) -> {ty}, h: fn() -> {ty}, t: fn(), a: {ty}) {ret}{{\n{}\n}}\n",
        lines.join("\n")
    )
}

/// The closures that a program gives as `f`, `h` and `t`.
const TAKERS: &[&str] = &[
    "|x: &P| { z = x\nx }",
    "|x: &P| { z = x\nx }",
    "|x: &P| { let o = z\nz = x\no }",
    "|x: &P| z",
    "|x: &P| x",
    "|x: &P| { print(x.n)\nx }",
    "|x: &P| { print(z.n)\nx }",
    "|x: &P| { w.push(p(5))\nx }",
    "|x: &P| { w.push(p(5))\nprint(x.n)\n&v[0] }",
    "|x: &P| &w[0]",
];
const GIVERS: &[&str] = &[
    "|| &v[0]",
    "|| &w[0]",
    "|| &w[0]",
    "|| z",
    "|| { print(z.n)\n&w[0] }",
    "|| { w.push(p(6))\n&v[0] }",
];
const ACTORS: &[&str] = &[
    "|| ()",
    "|| ()",
    "|| print(z.n)",
    "|| w.push(p(7))",
    "|| { z = &v[0] }",
    "|| { z = &w[0] }",
];
const PLACES: &[&str] = &["&v[0]", "&w[0]", "&w[0]"];

/// The program of `seed`, and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let count = 1 + rng.below(3);
    let generic: Vec<bool> = (0..count).map(|_| rng.chance(60)).collect();
    let mut src = HEAD.to_string();
    for i in 0..count {
        src.push_str(&callee(&mut rng, i, &generic));
    }
    let mut lines = vec![
        "let v = [p(1)]".to_string(),
        "let w = [p(2)]".to_string(),
        format!("let z = {}", rng.pick(PLACES)),
    ];
    let mut results = vec!["z".to_string()];
    for i in 0..=rng.below(3) {
        match rng.below(8) {
            0..=4 => {
                let to = rng.below(count);
                let args = [TAKERS, GIVERS, ACTORS, PLACES].map(|all| rng.pick(all));
                let call = format!("c{to}({})", args.join(", "));
                if generic[to] {
                    lines.push(format!("let q{i} = {call}"));
                    results.push(format!("q{i}"));
                } else {
                    lines.push(call);
                }
            }
            5 | 6 => lines.push(rng.pick(&["w.push(p(8))", "v.push(p(9))"]).to_string()),
            _ => lines.push("z = &v[0]".to_string()),
        }
    }
    if rng.chance(40) {
        lines.push("w.push(p(3))".to_string());
    }
    lines.push(format!("print({}.n)", rng.pick(&results)));
    src.push_str("fn main() {\n");
    src.push_str(&lines.join("\n"));
    src.push_str("\n}\n");
    (src, format!("{count} functions"))
}

#[test]
fn a_fault_of_a_callback_that_keeps_a_value_is_an_error() {
    let results = outcomes("CALLBACK_ARGS", 6000, program);
    assert_faults("CALLBACK_ARGS", &results);
}

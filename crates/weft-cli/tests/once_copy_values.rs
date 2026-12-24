//! A generated differential test of the checker for functions that copy a
//! `once` closure.
//!
//! The copies of a closure share one environment, so only one copy of a `once`
//! closure can run. A function of the program gets closures as arguments, or
//! in a list, and moves them through locals, lists, other closures, scopes and
//! other functions. It runs some of them, stores some of them behind a
//! reference argument, and gives some of them back. The caller runs each
//! closure that it gets. So the caller and the function together run a closure
//! one time, or two times (W0302 and W0502), or not at all (W0601, for a
//! closure that holds a linear value).
//!
//! Each program where the oracle finds a fault must have a checker error, and
//! the fact oracle must accept each program that the checker accepts
//! (`differential/seeded.rs`). `ONCE_COPY_VALUES_FROM` and
//! `ONCE_COPY_VALUES_COUNT` select other seeds, `ONCE_COPY_VALUES_FP=1` prints
//! each false positive, and `ONCE_COPY_VALUES_GAP=1` prints each body of the
//! proof gap.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{self, Case, Outcome, Rng};
use std::sync::OnceLock;

/// The number of programs.
const COUNT: u64 = 8_000;

/// The functions of each program. `F` is the type of the closures.
const HEAD: &str = r"linear struct Tx { id: u64 }
struct Pr { a: F, b: F }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn commit(t: Tx) { let Tx(i) = t; print(i) }
fn total(v: Vec<u64>) { print(v.len()) }
fn put(l: &Vec<F>, f: F) / mut(l) { l.push(f) }
fn first(l: &Vec<F>) -> F { l[0] }
fn same(f: F) -> F { f }
fn same_of<T>(x: T) -> T { x }
fn pair(f: F, g: F) -> (F, F) { (g, f) }
fn both(f: F, g: F) -> Vec<F> { [f, g] }
fn pick(k: bool, f: F, g: F) -> (F, F) { if k { (f, g) } else { (g, f) } }
";

/// The type of the result of the function.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Out {
    Unit,
    One,
    Two,
    Fields,
    Maybe,
    List,
}

struct Gen {
    r: Rng,
    names: u32,
    /// The closures hold a linear value.
    linear: bool,
    /// The function values that a statement can use.
    vals: Vec<String>,
    /// The local lists.
    lists: Vec<String>,
    /// The function has the list `w` as an argument that it can change.
    store: bool,
}

impl Gen {
    fn name(&mut self) -> String {
        self.names += 1;
        format!("x{}", self.names)
    }

    /// A statement that runs `f`.
    fn run(&self, f: &str) -> String {
        if self.linear {
            format!("commit({f}())")
        } else {
            format!("{f}()")
        }
    }

    /// The statements that run the closures of list `l`. The checker accepts a list
    /// of linear closures only if the function reads one element.
    fn run_list(&self, l: &str) -> Vec<String> {
        if self.linear {
            return vec![format!("let h{l} = {l}[0]"), self.run(&format!("h{l}"))];
        }
        let one = format!(
            "match {l}.pop() {{ Some(h) => {}, None => {{}} }}",
            self.run("h")
        );
        vec![one; 4]
    }

    /// A function value. Most times no later statement uses it again.
    fn val(&mut self) -> String {
        if self.vals.is_empty() || self.r.chance(3) {
            return "item".to_string();
        }
        let i = self.r.below(self.vals.len());
        if self.r.chance(9) {
            return self.vals[i].clone();
        }
        self.vals.remove(i)
    }

    /// A value of [`Gen::val`], maybe through a function.
    fn arg(&mut self) -> String {
        let v = self.val();
        match self.r.below(12) {
            0 => format!("same({v})"),
            1 => format!("same_of({v})"),
            _ => v,
        }
    }

    /// A list that a statement can put a value into.
    fn list(&mut self) -> Option<String> {
        let mut all = self.lists.clone();
        if self.store {
            all.push("w".to_string());
        }
        (!all.is_empty()).then(|| self.r.pick(&all))
    }

    /// A statement that puts a value into a list.
    fn push(&mut self) -> Option<String> {
        let l = self.list()?;
        let v = self.arg();
        let to = if l == "w" { l.clone() } else { format!("&{l}") };
        Some(match self.r.below(10) {
            0..=4 => format!("{l}.push({v})"),
            5 | 6 => format!("put({to}, {v})"),
            7 => format!("scope {{ s => {l}.push({v}) }}"),
            8 => {
                let o = self.arg();
                format!("if k {{ {l}.push({v}) }} else {{ {l}.push({o}) }}")
            }
            _ => {
                let n = self.r.pick(&["1", "1", "2"]);
                format!("for i in 0..{n} {{ {l}.push({v}) }}")
            }
        })
    }

    fn stmt(&mut self) -> String {
        let r = self.r.below(100);
        let x = self.name();
        match r {
            0..=17 => {
                let v = self.arg();
                self.vals.push(x.clone());
                format!("let {x} = {v}")
            }
            18..=29 => {
                let mut items = vec![self.arg()];
                if self.r.chance(50) {
                    items.push(self.arg());
                }
                self.lists.push(x.clone());
                format!("let {x} = [{}]", items.join(", "))
            }
            30..=34 => {
                let (a, b) = (self.arg(), self.arg());
                self.lists.push(x.clone());
                format!("let {x} = both({a}, {b})")
            }
            35..=46 => {
                let (a, b) = (self.arg(), self.arg());
                let y = self.name();
                let v = match self.r.below(4) {
                    0 => format!("pair({a}, {b})"),
                    1 => format!("pick(k, {a}, {b})"),
                    2 => format!("({a}, {b})"),
                    _ => format!("if k {{ ({a}, {b}) }} else {{ ({b}, {a}) }}"),
                };
                self.vals.extend([x.clone(), y.clone()]);
                format!("let ({x}, {y}) = {v}")
            }
            47..=57 => {
                let v = self.val();
                self.vals.push(x.clone());
                format!("let {x} = || {v}()")
            }
            58..=64 => {
                let v = self.val();
                self.run(&v)
            }
            65..=72 if !self.lists.is_empty() => {
                let l = self.r.pick(&self.lists.clone());
                if self.r.chance(80) {
                    self.lists.retain(|x| *x != l);
                }
                let v = self.r.pick(&[format!("{l}[0]"), format!("first(&{l})")]);
                self.vals.push(x.clone());
                format!("let {x} = {v}")
            }
            _ => self.push().unwrap_or_else(|| "print(0)".to_string()),
        }
    }

    /// The result of the function.
    fn result(&mut self, out: Out) -> String {
        match out {
            Out::Unit => "()".to_string(),
            Out::One => self.arg(),
            Out::Two => format!("({}, {})", self.arg(), self.arg()),
            Out::Fields => format!("Pr {{ a: {}, b: {} }}", self.arg(), self.arg()),
            Out::Maybe => format!("Some({})", self.arg()),
            Out::List => match self.lists.pop() {
                Some(l) => l,
                None => format!("[{}]", self.arg()),
            },
        }
    }
}

/// The program of `seed`, and its kind for the report.
fn program(seed: u64) -> (String, String) {
    let mut r = Rng(seed);
    let linear = r.chance(45);
    let params = 1 + r.below(3);
    let store = r.chance(35);
    let names: Vec<String> = ["f", "g", "h"][..params]
        .iter()
        .map(ToString::to_string)
        .collect();
    let mut g = Gen {
        r,
        names: 0,
        linear,
        vals: names.clone(),
        lists: Vec::new(),
        store,
    };
    let out = if store && g.r.chance(50) {
        Out::Unit
    } else {
        g.r.pick(&[
            Out::One,
            Out::Two,
            Out::Two,
            Out::Fields,
            Out::Maybe,
            Out::List,
        ])
    };
    let mut body: Vec<String> = (0..g.r.below(4)).map(|_| g.stmt()).collect();
    if store && !body.iter().any(|s| s.contains('w')) {
        let v = g.arg();
        body.push(format!("w.push({v})"));
    }
    let result = g.result(out);
    if linear {
        // The function gives or runs the most of its linear closures.
        for v in std::mem::take(&mut g.vals) {
            if g.r.chance(92) {
                let run = g.run(&v);
                body.push(run);
            }
        }
    }
    body.push(result);
    let ty = match out {
        Out::Unit => "()",
        Out::One => "F",
        Out::Two => "(F, F)",
        Out::Fields => "Pr",
        Out::Maybe => "Option<F>",
        Out::List => "Vec<F>",
    };
    let list = if store { "w: &Vec<F>, " } else { "" };
    let row = if store { " / mut(w)" } else { "" };
    let ps: Vec<String> = names.iter().map(|n| format!("{n}: F")).collect();
    let callee = format!(
        "fn copy({list}{}, k: bool) -> {ty}{row} {{ {} }}\n",
        ps.join(", "),
        body.join("; ")
    );

    // The caller makes the closures, calls the function and runs what it gets.
    let mut main = Vec::new();
    for n in &names {
        let made = if linear {
            format!("let v{n} = begin(1)")
        } else {
            format!("let v{n} = [1]")
        };
        let run = if linear {
            format!("|| v{n}")
        } else {
            format!("|| total(v{n})")
        };
        main.extend([made, format!("let {n} = {run}")]);
    }
    if store {
        main.push("let w: Vec<F> = Vec.new()".to_string());
    }
    let list = if store { "&w, " } else { "" };
    let call = format!("copy({list}{}, k)", names.join(", "));
    let before = main.len();
    let mut used = |g: &mut Gen, f: &str| {
        if linear || g.r.chance(85) {
            main.push(g.run(f));
        }
    };
    let bind = match out {
        Out::Unit => call,
        Out::One => {
            used(&mut g, "y");
            format!("let y = {call}")
        }
        Out::Two => {
            used(&mut g, "y");
            used(&mut g, "z");
            format!("let (y, z) = {call}")
        }
        Out::Fields => {
            used(&mut g, "y");
            used(&mut g, "z");
            format!("let Pr(y, z) = {call}")
        }
        Out::Maybe => {
            let run = g.run("y");
            format!("match {call} {{ Some(y) => {run}, None => {{}} }}")
        }
        Out::List => {
            main.extend(g.run_list("y"));
            format!("let y = {call}")
        }
    };
    // The call is before the runs of its result.
    main.insert(before, bind);
    if store {
        main.extend(g.run_list("w"));
    }
    if g.r.chance(5) {
        let n = g.r.pick(&names);
        let run = g.run(&n);
        main.push(run);
    }
    let (f, item) = if linear {
        ("fn() -> Tx", "fn item() -> Tx { begin(7) }")
    } else {
        ("fn()", "fn item() { print(7) }")
    };
    let typed = |s: &str| {
        s.replace(": F", &format!(": {f}"))
            .replace("<F>", &format!("<{f}>"))
            .replace("(F, F)", &format!("({f}, {f})"))
            .replace("-> F", &format!("-> {f}"))
    };
    let k = g.r.pick(&["true", "false"]);
    let src = format!(
        "{}{item}\n{}fn case(k: bool) {{\n    {}; ()\n}}\nfn main() {{ case({k}) }}\n",
        typed(HEAD),
        typed(&callee),
        typed(&main.join("; "))
    );
    let kind = format!(
        "{out:?}{}{}",
        if store { " store" } else { "" },
        if linear { " linear" } else { "" }
    );
    (src.replace("; ", "\n    "), kind)
}

/// The cases and their outcomes, computed one time for the tests.
fn outcomes() -> &'static [(Case, Outcome)] {
    static ALL: OnceLock<Vec<(Case, Outcome)>> = OnceLock::new();
    ALL.get_or_init(|| seeded::outcomes("ONCE_COPY_VALUES", COUNT, program))
}

#[test]
fn each_second_run_of_a_copied_closure_is_an_error() {
    seeded::assert_sound("ONCE_COPY_VALUES", outcomes());
}

/// The most bodies of the cases that have no proof while the checker accepts
/// their function (the soundness gap of track P), at the last count. When a
/// change closes a part of the gap, decrease the count.
const GAP_BODIES: usize = 0;

/// The proof coverage of the cases: the count of the bodies in the gap must
/// not grow.
#[test]
fn the_proof_gap_of_the_copied_closures_does_not_grow() {
    let gap = seeded::gap("ONCE_COPY_VALUES", outcomes());
    assert_eq!(
        gap, GAP_BODIES,
        "the soundness gap of the copied closures changes: {gap}, at most {GAP_BODIES}"
    );
}

//! A differential test of the checker for closures that code keeps in a place
//! that lives longer than the locals that they read.
//!
//! A closure stores a closure over its own local in a variable of its maker
//! (`|| { let u = [1]; g = || print(u[0]) }`). A function gives a callback a
//! closure over a local, or over a parameter, and the callback keeps it
//! (`hold(|h| { g = h })`). The place is a variable, a list, an option, a
//! struct or an `Rc` object. A run of the closure that the oracle finds to read
//! a local that is gone, or a changed place, must be an error of the checker.
//!
//! `KEPT_CLOSURES_FROM` and `KEPT_CLOSURES_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types and the fixed functions of each program.
const HEAD: &str = r"struct J { f: fn(), n: u64 }
effect K { fn keep(h: fn()) }
fn run(f: fn()) { f() }
fn wrap(h: fn()) -> fn() { || h() }
fn add(l: &Vec<fn()>, h: fn()) / mut(l) { l.push(h) }
fn grow(v: &Vec<u64>) / mut(v) { v.push(1) }
";

/// The names in scope.
#[derive(Clone, Default)]
struct Scope {
    /// The lists of numbers that the code can change.
    lists: Vec<String>,
    /// The expressions of type `u64`.
    nums: Vec<String>,
    /// The expressions of type `fn()`.
    fns: Vec<String>,
    /// The variables that keep a function, each with its kind.
    slots: Vec<(char, String)>,
}

/// The writer of the statements.
struct Writer<'a> {
    rng: &'a mut Rng,
    /// The number of names made.
    made: usize,
    /// The functions that the statements call.
    items: Vec<String>,
}

impl Writer<'_> {
    /// A new name that starts with `stem`.
    fn name(&mut self, stem: &str) -> String {
        self.made += 1;
        format!("{stem}{}", self.made)
    }

    /// One of `names`. The last ones, of the innermost locals, are the most
    /// frequent.
    fn near(&mut self, names: &[String]) -> String {
        let from = if self.rng.chance(70) {
            names.len().saturating_sub(3)
        } else {
            0
        };
        self.rng.pick(&names[from..])
    }

    /// A `let` of a local that a closure can read.
    fn local(&mut self, sc: &mut Scope) -> String {
        let (u, n) = (self.name("u"), self.rng.below(9));
        if self.rng.chance(75) {
            sc.nums.push(format!("{u}[0]"));
            sc.lists.push(u.clone());
            format!("let {u} = [{n}]")
        } else {
            let old = self.near(&sc.lists);
            sc.nums.push(format!("{u}[0]"));
            format!("let {u} = &{old}")
        }
    }

    /// A `let` of a variable that keeps a function.
    fn slot(&mut self, sc: &mut Scope) -> String {
        let kind = self.rng.pick(&['g', 'g', 'l', 'l', 'o', 'j', 'c']);
        let s = self.name("s");
        sc.slots.push((kind, s.clone()));
        match kind {
            'g' => format!("let {s} = || print(0)"),
            'l' if self.rng.chance(50) => format!("let {s}: Vec<fn()> = []"),
            'l' => format!("let {s}: Vec<fn()> = [|| print(0)]"),
            'o' => format!("let {s}: Option<fn()> = None"),
            'j' => format!("let {s} = J {{ f: || print(0), n: 1 }}"),
            _ => format!("let {s} = Rc.new(J {{ f: || print(0), n: 1 }})"),
        }
    }

    /// A function value of type `fn()`.
    fn value(&mut self, sc: &Scope) -> String {
        if !sc.fns.is_empty() && self.rng.chance(65) {
            let h = self.near(&sc.fns);
            return match self.rng.below(5) {
                0 => {
                    let k = self.name("k");
                    format!("|| {{ let {k} = {h}\n{k}() }}")
                }
                1 => format!("wrap({h})"),
                _ => h,
            };
        }
        format!("|| print({})", self.near(&sc.nums))
    }

    /// A store of a function value in a variable of `sc`.
    fn store(&mut self, sc: &Scope) -> String {
        let value = self.value(sc);
        let (kind, s) = self.rng.pick(&sc.slots);
        match (kind, self.rng.below(3)) {
            ('g', _) => format!("{s} = {value}"),
            ('l', 0) => format!("{s} = [{value}]"),
            ('l', 1) => format!("add(&{s}, {value})"),
            ('l', _) => format!("{s}.push({value})"),
            ('o', _) => format!("{s} = Some({value})"),
            ('j', 0) => format!("{s} = J {{ f: {value}, n: 2 }}"),
            (_, _) => format!("{s}.f = {value}"),
        }
    }

    /// A run of what a variable of `sc` keeps.
    fn run(&mut self, sc: &Scope) -> String {
        let (kind, s) = self.rng.pick(&sc.slots);
        let k = self.name("k");
        let end = self.rng.pick(&["", "", "run"]);
        let run = |f: &str| match end {
            "" => format!("{f}()"),
            _ => format!("run({f})"),
        };
        match kind {
            'g' => run(&s),
            'l' => format!(
                "if {s}.len() > 0 {{ let {k} = {s}[{s}.len() - 1]\n{} }}",
                run(&k)
            ),
            'o' => format!("match {s} {{ Some({k}) => {}, None => () }}", run(&k)),
            _ => format!("let {k} = {s}.f\n{}", run(&k)),
        }
    }

    /// A call of a new function that gives its callback a closure. The
    /// callback is `|h| { .. }` with statements of `sc`.
    fn hold(&mut self, depth: usize, sc: &Scope) -> String {
        let (t, h) = (self.name("hold"), self.name("h"));
        let given = self.rng.chance(40);
        let mut own = Scope {
            nums: vec!["9".to_string()],
            ..Scope::default()
        };
        if given {
            own.nums = vec!["a[0]".to_string()];
        }
        let mut body: Vec<String> = Vec::new();
        for _ in 0..self.rng.below(3) {
            let (u, n) = (self.name("u"), self.rng.below(9));
            own.nums.push(format!("{u}[0]"));
            body.push(format!("let {u} = [{n}]"));
        }
        for _ in 0..self.rng.below(2) {
            let k = self.name("k");
            body.push(format!("let {k} = {}", self.value(&own)));
            own.fns.push(k);
        }
        let value = self.value(&own);
        let (ty, arg, mut inner) = (self.rng.below(5), value, sc.clone());
        let (ty, arg) = match ty {
            0 => {
                inner.fns.push(format!("{h}.f"));
                ("J", format!("J {{ f: {arg}, n: 3 }}"))
            }
            1 => {
                inner.fns.push(format!("{h}.0"));
                ("(fn(), u64)", format!("({arg}, 3)"))
            }
            _ => {
                inner.fns.push(h.clone());
                ("fn()", arg)
            }
        };
        body.push(match self.rng.below(4) {
            0 => format!("for i in 0..2 {{ f({arg}) }}"),
            1 => format!("f({arg})\nf({arg})"),
            _ => format!("f({arg})"),
        });
        let (body, param) = (body.join("\n"), if given { "a: &Vec<u64>, " } else { "" });
        self.items
            .push(format!("fn {t}({param}f: fn({ty})) {{ {body} }}\n"));
        let code = self.block(depth + 1, &inner);
        // Most callbacks keep the closure.
        let code = if self.rng.chance(60) && !sc.slots.is_empty() {
            format!("{}\n{code}", self.store(&inner))
        } else {
            code
        };
        let first = if given {
            format!("&{}, ", self.near(&sc.lists))
        } else {
            String::new()
        };
        if self.rng.chance(20) {
            let k = self.name("k");
            format!("let {k} = |{h}: {ty}| {{\n{code}\n}}\n{t}({first}{k})")
        } else {
            format!("{t}({first}|{h}| {{\n{code}\n}})")
        }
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
            0..=17 => self.local(sc),
            18..=23 => self.slot(sc),
            24..=43 => self.store(sc),
            44..=55 => self.run(sc),
            56..=70 if depth < 4 => self.hold(depth, sc),
            71..=79 if depth < 4 => {
                let (k, body) = (self.name("k"), self.block(depth + 1, sc));
                let call = self.rng.pick(&["", "()", "()"]);
                let call = if call.is_empty() {
                    String::new()
                } else {
                    format!("\n{k}{call}")
                };
                format!("let {k} = || {{\n{body}\n}}{call}")
            }
            80..=84 if depth < 4 => format!("run(|| {{\n{}\n}})", self.block(depth + 1, sc)),
            85..=88 if depth < 4 => format!("{{\n{}\n}}", self.block(depth + 1, sc)),
            89..=91 if depth < 4 => {
                let h = self.name("h");
                let mut inner = sc.clone();
                inner.fns.push(h.clone());
                let clause = self.store(&inner);
                let mut handled = sc.clone();
                let u = self.local(&mut handled);
                let value = self.value(&handled);
                format!(
                    "handle K {{ fn keep({h}) {{ {clause}\nresume(()) }} }} in {{\n{u}\nkeep({value})\n{}\n}}",
                    self.block(depth + 1, sc)
                )
            }
            92..=95 => {
                let u = self.near(&sc.lists);
                self.rng.pick(&[
                    format!("{u} = [7]"),
                    format!("{u}.push(2)"),
                    format!("grow(&{u})"),
                ])
            }
            _ => format!("print({})", self.near(&sc.nums)),
        }
    }
}

/// The program of `seed`, and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let mut writer = Writer {
        rng: &mut rng,
        made: 0,
        items: Vec::new(),
    };
    let mut sc = Scope {
        lists: vec!["z".to_string()],
        nums: vec!["z[0]".to_string()],
        ..Scope::default()
    };
    let first = writer.slot(&mut sc);
    let count = 2 + writer.rng.below(4);
    let mut lines: Vec<String> = (0..count).map(|_| writer.stmt(0, &mut sc)).collect();
    lines.push(writer.run(&sc));
    let kind = format!("{} functions", writer.items.len().min(3));
    let items = writer.items.concat();
    let body = lines.join("\n");
    let src = format!("{HEAD}{items}fn main() {{\nlet z = [5]\n{first}\n{body}\n}}\n");
    (src, kind)
}

#[test]
fn a_run_of_a_kept_closure_over_a_local_that_is_gone_is_an_error() {
    let results = outcomes("KEPT_CLOSURES", 8000, program);
    assert_faults("KEPT_CLOSURES", &results);
}
